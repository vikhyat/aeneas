(** Ownership at terminal statements and across the frame-pop transfer.
    Location 0 denotes a local, 1 the return value, and a+2 abstraction a.
    Emit identities rather than counts so a duplicated or misdirected
    transfer can be distinguished from a preserved one. *)
open Expressions
open Values
open Contexts

let snapshot ~return_slot (ctx : eval_ctx) result =
  let facts = ref [] in
  let add owner kind id aux =
    facts := ((owner * 16) + kind) :: id :: aux :: !facts
  in
  let loan owner kind bid = add owner kind (BorrowId.to_int bid) 0 in
  let reader owner kind bid sid =
    add owner kind (BorrowId.to_int bid) (SharedBorrowId.to_int sid)
  in
  let symbolic owner kind id = add owner kind (SymbolicValueId.to_int id) 0 in
  let in_frame = ref true in
  let visitor =
    object
      inherit [_] iter_eval_ctx as super
      method! visit_EFrame _ = in_frame := false
      method! visit_EBinding _ binder v =
        let loc = match binder with
          | BVar var when return_slot && !in_frame && var.index = LocalId.zero -> 1
          | _ -> 0
        in
        super#visit_EBinding loc binder v
      method! visit_EAbs _ a = super#visit_EAbs (AbsId.to_int a.abs_id + 2) a
      method! visit_loan_content loc lc =
        (match lc with
        | VMutLoan id -> loan loc 0 id
        | VSharedLoan (id, _) -> loan loc 1 id);
        super#visit_loan_content loc lc
      method! visit_aloan_content loc lc =
        (match lc with
        | AMutLoan (_, id, _) -> loan loc 0 id
        | ASharedLoan (_, id, _, _) -> loan loc 1 id
        | AIgnoredMutLoan (Some id, _) -> loan loc 5 id
        | _ -> ());
        super#visit_aloan_content loc lc
      method! visit_borrow_content loc bc =
        (match bc with
        | VMutBorrow (id, _) -> loan loc 2 id
        | VSharedBorrow (id, sid) -> reader loc 3 id sid
        | VReservedMutBorrow (id, sid) -> reader loc 4 id sid);
        super#visit_borrow_content loc bc
      method! visit_aborrow_content loc bc =
        (match bc with
        | AMutBorrow (_, id, _) -> loan loc 2 id
        | ASharedBorrow (_, id, sid) -> reader loc 3 id sid
        | AIgnoredMutBorrow (Some id, _) -> loan loc 5 id
        | _ -> ());
        super#visit_aborrow_content loc bc
      method! visit_abstract_shared_borrow loc = function
        | AsbBorrow (id, sid) -> reader loc 6 id sid
        | AsbProjReborrows p -> symbolic loc 7 p.sv_id
      method! visit_aproj loc p =
        (match p with
        | AProjBorrows { proj; _ } -> symbolic loc 7 proj.sv_id
        | AProjLoans { proj; _ } -> symbolic loc 8 proj.sv_id
        | _ -> ());
        super#visit_aproj loc p
      method! visit_VSymbolic loc sv = symbolic loc 9 sv.sv_id
    end
  in
  visitor#visit_eval_ctx 0 ctx;
  Option.iter (visitor#visit_tvalue 1) result;
  !facts

let emit kind before after =
  let numbers = kind :: List.length before :: (before @ after) in
  TransferGraph.emit ("exit " ^ String.concat " " (List.map string_of_int numbers))

let terminal kind ctx =
  if !TransferGraph.directory <> "" then
    emit kind (snapshot ~return_slot:true ctx None) []

(* The interpreter does not execute the failure handler. Observe the
   erased LLBC prefix at statement entry, before operand moves. Each
   referenced local carries its frame-local pre-state. Unknown effects
   stay explicit, including projected moves and destructor calls. *)
(* The transfer exporter only runs in sequential mode. Statement IDs
   are refreshed by the prepasses, so retain the enclosing declaration
   and the original handler block ID as well. *)
let current_function = ref None

let unwind (ctx : eval_ctx) (st : LlbcAst.statement) =
  let open LlbcAst in
  let record ?(unknown = false) kind operands (cleanup : block) =
    let locals = Hashtbl.create 16 in
    let rec collect = function
      | [] | EFrame :: _ -> ()
      | EBinding (BVar var, v) :: rest ->
          let state = match v.value with VBottom -> 1 | VLiteral _ -> 2 | _ -> 3 in
          Hashtbl.replace locals var.index state;
          collect rest
      | _ :: rest -> collect rest
    in
    collect ctx.env;
    let local op id =
      (op, LocalId.to_int id, Option.value ~default:0 (Hashtbl.find_opt locals id))
    in
    let opaque = (8, 0, 0) in
    let place op (p : place) =
      match p.kind with PlaceLocal id -> local op id | _ -> opaque
    in
    let initial = List.filter_map (function
      | Move p -> Some (place 0 p)
      | Copy _ | Constant _ -> None
      | Read _ -> Some opaque) operands in
    let step (s : statement) =
      match s.kind with
      | StorageDead id -> local 1 id
      | Drop (p, _, Conditional, _) -> place 2 p
      | Drop (p, _, Precise, _) -> place 3 p
      | UnwindResume -> (4, 0, 0)
      | UnwindTerminate _ -> (5, 0, 0)
      | UndefinedBehavior -> (6, 0, 0)
      | Break n -> (7, n, 0)
      | Nop -> (9, 0, 0)
      | _ -> opaque
    in
    let initial = if unknown then [opaque] else initial in
    let ops = initial @ List.map step cleanup.statements in
    (* A handler can jump to code mentioning locals that never occur in
       its immediate prefix. Snapshot all slots, including holes. *)
    let size = Hashtbl.fold (fun id _ n -> Stdlib.max n (LocalId.to_int id + 1)) locals 0 in
    let frame = Bytes.make size '0' in
    Hashtbl.iter (fun id state ->
        Bytes.set frame (LocalId.to_int id) (Char.chr (48 + state))) locals;
    let fid = FunDeclId.to_int (Option.get !current_function) in
    TransferGraph.emit (Printf.sprintf "frame %d %d %s" fid (List.length initial)
      (Bytes.to_string frame));
    let b = Buffer.create 128 in
    Printf.bprintf b "unwind %d %d %d %d" kind
      (StatementId.to_int st.statement_id) (BlockId.to_int cleanup.block_id)
      (List.length ops);
    List.iter (fun (op, id, state) -> Printf.bprintf b " %d %d %d" op id state) ops;
    TransferGraph.emit (Buffer.contents b)
  in
  let args (call : call) =
    match call.func with
    | FnOpRegular _ -> call.args
    | FnOpDynamic (operand, _) -> operand :: call.args
  in
  match st.kind with
  | Call (call, _, cleanup) -> record 0 (args call) cleanup
  | Drop (p, _, _, cleanup) -> record 1 [Move p] cleanup
  | Assert (a, AbortPanic, cleanup) -> record 2 [a.cond] cleanup
  | Assert (_, _, cleanup) ->
      (* Failure is termination or UB, rather than an ordinary unwind. *)
      record ~unknown:true 2 [] cleanup
  | Panic (call, cleanup) -> record 3 (args call) cleanup
  | DropEmptyBox (p, cleanup) -> record 4 [Move p] cleanup
  | _ -> ()
