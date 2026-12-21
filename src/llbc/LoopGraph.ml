(** Export the two sides of outer-exit lowering for independent replay.
    Instructions are interned structurally in one table shared by both
    graphs. Scratch flags, result transfers and jumps have explicit
    instructions. A changed operation (including a different switch table or
    cleanup) gets a distinct label. No matching relation is assumed. *)
open Types
open Expressions
open LlbcAst

let directory = ref ""

let write id option_id (before : expr_body) (after : expr_body) =
  let labels = Hashtbl.create 32 in
  let label k =
    match Hashtbl.find_opt labels k with
    | Some n -> n
    | None ->
        let n = Hashtbl.length labels + 1 in
        Hashtbl.add labels k n;
        n
  in
  let first = List.length before.locals.locals in
  let ret = (List.hd before.locals.locals).local_ty in
  if List.take first after.locals.locals <> before.locals.locals
     || before.locals.arg_count <> after.locals.arg_count then
    failwith "Loop lowering changed input locals";
  List.iteri (fun i local ->
    if LocalId.to_int local.index <> i then failwith "Non-contiguous local IDs")
    after.locals.locals;
  let graph channel target (body : block) =
    (* Local zero is the result. When a distinct Option slot transports
       it, record moves and the discriminant test separately. *)
    let fresh i = target && LocalId.to_int i >= first in
    let slots =
      List.filter_map (fun v ->
        match v.local_ty with
        | TAdt ({id; generics = {types = [ty]; _}; _} as tref)
          when fresh v.index && Some id = option_id && ty = ret ->
            Some (v.index, tref)
        | _ -> None) after.locals.locals
    in
    let slot i t = List.mem (i,t) slots in
    let none = VariantId.zero and some = VariantId.of_int 1 in
    let next = ref 0 in
    let reserve () = let n = !next in incr next; n in
    let emit n opcode args =
      Printf.fprintf channel "%d %s" n opcode;
      List.iter (Printf.fprintf channel " %d") args;
      output_char channel '\n'
    in
    (* Identical cleanup tails recur at many unwind sites. Share a
       vertex only when its opcode and all destinations are identical. *)
    let nodes = Hashtbl.create 256 in
    let node op args =
      match Hashtbl.find_opt nodes (op, args) with
      | Some n -> n
      | None ->
          let n = reserve () in
          Hashtbl.add nodes (op, args) n;
          emit n op args;
          n
    in
    (* Reject ordinary reads of a transported result. A move to a
       scratch slot would change what such a read observes. Check the
       event operands independently of the lowering pass's analysis. *)
    let operands = object
      inherit [_] iter_statement
      method! visit_local_id () i =
        if LocalId.to_int i >= first || (slots <> [] && i = LocalId.zero) then
          failwith "Unexpected scratch or transported result operand"
    end in
    let event k edges =
      (match k with
       | StorageLive i when i = LocalId.zero -> ()
       | Assign ({kind = PlaceLocal i; _}, rhs) when i = LocalId.zero ->
           operands#visit_rvalue () rhs
       | Call (call, {kind = PlaceLocal i; _}, _) when i = LocalId.zero ->
           operands#visit_call () call
       | _ ->
           operands#visit_statement () {span = body.span; statement_id = StatementId.zero;
                                       kind = k; comments_before = []});
      node "event" (label k :: edges)
    in
    let flag id =
      fresh id && (List.nth after.locals.locals (LocalId.to_int id)).local_ty = TScalar TBool
    in
    (* Check handlers up to their boundary. Falling out of a cleanup
       is distinct from taking a normal edge that initialized a result. *)
    let cleanup_end = node "unwind" [] in
    let empty : block = { before.body with statements = []; block_id = BlockId.zero } in
    let rec block stack tail (b : block) =
      List.fold_right (step stack) b.statements tail
    and step stack (s : statement) tail =
      match s.kind with
      | Loop b ->
          let header = reserve () in
          let entry = block ((header, tail) :: stack) header b in
          emit header "jump" [entry];
          header
      | Break n -> snd (List.nth stack n)
      | Continue n -> node "back" [fst (List.nth stack n)]
      | Assign ({kind = PlaceLocal id; ty = TScalar TBool},
          Use (Constant {kind = CBool b; ty = TScalar TBool}, NoRetag))
        when flag id -> node "set" [LocalId.to_int id; Bool.to_int b; tail]
      | Switch ({scrutinee = SwitchValue (Move {kind = PlaceLocal id; ty = TScalar TBool});
                 branches = [({kind = CBool true; _}, yes); ({kind = CBool false; _}, no)];
                 fallback = None}, [a; b])
        when flag id && yes = BranchId.zero && no = BranchId.of_int 1 ->
          node "test" [LocalId.to_int id; block stack tail a; block stack tail b]
      | Assign ({kind = PlaceLocal i; ty = TAdt t},
                Aggregate (AggregatedAdt (u, Some v, None), []))
        when slot i t && t = u && v = none ->
          node "init" [LocalId.to_int i; tail]
      | Assign ({kind = PlaceLocal i; ty = TAdt t},
                Aggregate (AggregatedAdt (u, Some v, None),
                           [Move {kind = PlaceLocal r; ty}]))
        when slot i t && t = u && v = some && r = LocalId.zero && ty = ret ->
          node "save" [LocalId.to_int i; tail]
      | Assign ({kind = PlaceLocal r; ty},
                Use (Move {kind = PlaceProjection ({kind = PlaceLocal i; ty = TAdt t},
                    Field (Some v, f)); ty = elem}, NoRetag))
        when slot i t && v = some && f = FieldId.zero && r = LocalId.zero
             && ty = ret && elem = ret ->
          node "restore" [LocalId.to_int i; tail]
      | Switch ({scrutinee = SwitchDiscriminant {kind = PlaceLocal i; ty = TAdt t};
                 branches = [({kind = CDiscriminant (u, a); _}, yes);
                             ({kind = CDiscriminant (v, b); _}, no)];
                 fallback = None}, [x; y])
        when slot i t && u = t && v = t && a = some && b = none
             && yes = BranchId.zero && no = BranchId.of_int 1 ->
          node "peek" [LocalId.to_int i; block stack tail x; block stack tail y]
      | Call (call, dest, unwind) ->
          let normal =
            match dest.kind with
            | PlaceLocal r when slots <> [] && r = LocalId.zero -> node "produce" [tail]
            | _ -> tail
          in
          event (Call (call, dest, empty)) [normal; block stack cleanup_end unwind]
      | Drop (p, fn, kind, unwind) ->
          event (Drop (p, fn, kind, empty)) [tail; block stack cleanup_end unwind]
      | DropEmptyBox (p, unwind) ->
          event (DropEmptyBox (p, empty)) [tail; block stack cleanup_end unwind]
      | Assert (check, kind, unwind) ->
          event (Assert (check, kind, empty)) [tail; block stack cleanup_end unwind]
      | Panic (call, unwind) -> event (Panic (call, empty)) [block stack cleanup_end unwind]
      | Assign ({kind = PlaceLocal r; _}, _) when slots <> [] && r = LocalId.zero ->
          event s.kind [node "produce" [tail]]
      | Return when slots <> [] -> node "finish" [event Return []]
      | Switch (data, arms) ->
          event (Switch (data, [])) (List.map (block stack tail) arms)
      | Return | UndefinedBehavior | UnwindResume | UnwindTerminate _ ->
          event s.kind []
      | InlineAsm _ -> failwith "Inline assembly is unsupported in loop graphs"
      | _ -> event s.kind [tail]
    in
    let entry = block [] (node "fall" []) body in
    emit entry "entry" []
  in
  let name = Printf.sprintf "loop-%d.cfg" (FunDeclId.to_int id) in
  Out_channel.with_open_text (Filename.concat !directory name) (fun ch ->
    graph ch false before.body;
    graph ch true after.body)
