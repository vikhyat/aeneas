(** Snapshot the two substitutions and the result actually passed to
    synthesis. Structural atoms share one exact interning table per row.
    Individual rows are self-contained, even for speculative join attempts. *)
open Types
open Values
open Contexts

let intern () =
  let table = Hashtbl.create 32 in
  fun value ->
    match Hashtbl.find_opt table value with
    | Some id -> id
    | None ->
        let id = Hashtbl.length table in
        Hashtbl.add table value id;
        id

(* Zero separates records. The tag of a record is its first number. *)
let emit mode records =
  let buf = Buffer.create 256 in
  Printf.bprintf buf "join %d" mode;
  List.iter (fun row ->
      Buffer.add_string buf " 0";
      List.iter (fun n -> Printf.bprintf buf " %d" (n + 1)) row) records;
  TransferGraph.emit (Buffer.contents buf)

let values requested templates replacements outputs =
  (* The traversal replaces the value of a symbolic leaf, retaining its
     enclosing tvalue type. Encode that type separately. Child counts
     distinguish constructors, including empty ones. *)
  let atom = intern () in
  let fixed x = 2 * atom x in
  let sid = SymbolicValueId.to_int in
  let rec typed (v : tvalue) tail =
    fixed (`Type v.ty) :: raw v.value tail
  and raw v tail =
    match v with
    | VSymbolic sv ->
        (2 * sid sv.sv_id + 1) :: tail
    | VAdt a ->
        fixed (`Adt (a.variant_id, List.length a.fields)) ::
        List.fold_right typed a.fields tail
    | VBorrow (VMutBorrow (id, child)) ->
        fixed (`MutBorrow id) :: typed child tail
    | VLoan (VSharedLoan (id, child)) ->
        fixed (`SharedLoan id) :: typed child tail
    | VBottom | VLiteral _ | VBorrow (VSharedBorrow _ | VReservedMutBorrow _)
    | VLoan (VMutLoan _) -> fixed (`Leaf v) :: tail
  in
  let rows tag encode map =
    SymbolicValueId.Map.bindings map
    |> List.map (fun (id, v) -> tag :: sid id :: encode v [])
  in
  emit 0
    ((0 :: List.map sid requested) ::
     (rows 1 typed templates
      @ rows 2 (fun (v : tvalue) -> raw v.value) replacements
      @ rows 3 typed outputs))

let abstractions requested mapping joined outputs =
  let aid = AbsId.to_int and atom = intern () in
  let mapping = AbsId.InjSubst.bindings mapping
    |> List.map (fun (x, y) -> [1; aid x; aid y]) in
  let targets = List.filter_map (function
    | EAbs a -> Some [2; aid a.abs_id; atom a]
    | _ -> None) joined.env in
  let result = AbsId.Map.bindings outputs
    |> List.map (fun (id, a) -> [3; aid id; atom a]) in
  emit 1 ((0 :: List.map aid requested) :: (mapping @ targets @ result))

let order mode as_int bindings requested actual =
  let atom = intern () in
  let entries = List.map (fun (id, v) -> [1; as_int id; atom v]) bindings in
  emit mode ((0 :: List.map as_int requested) :: (2 :: List.map atom actual) :: entries)

(* A single break installs a continuation and flattens the abstraction
   tree. Export the full shape IDs for diagnostics, and the ordered live
   obligations separately. A move between two owners must remain visible. *)
let single_break expected actual incoming outgoing =
  let symbol = intern () and owner = intern () and shape = intern () in
  let value (v : tvalue) = match v.value with
    | VSymbolic sv -> symbol (sv, v.ty)
    | _ -> failwith "Expected a symbolic break output"
  in
  let input sv = symbol (sv, Substitute.erase_regions sv.sv_ty) in
  let identities xs = List.map (fun (a : abs) -> owner (a.abs_id, a.regions)) xs in
  let shapes xs = List.map (fun a -> shape a.avalues) xs in
  let atom = intern () in
  let facts (a : abs) =
    let rows = ref [] in
    let add x = rows := atom (a.abs_id, x) :: !rows in
    let visitor = object
      inherit [_] iter_tavalue as super
      method! visit_aloan_content () lc =
        (match lc with
        | AMutLoan (m, id, _) -> add (`WriterLoan (m, id))
        | ASharedLoan (m, id, _, _) -> add (`ReaderLoan (m, id))
        | _ -> ());
        super#visit_aloan_content () lc
      method! visit_aborrow_content () bc =
        (match bc with
        | AMutBorrow (m, id, _) -> add (`Writer (m, id))
        | ASharedBorrow (m, id, sid) -> add (`Reader (m, id, sid))
        | _ -> ());
        super#visit_aborrow_content () bc
      method! visit_abstract_shared_borrow () = function
        | AsbBorrow (id, sid) -> add (`Reader (PNone, id, sid))
        | AsbProjReborrows p -> add (`BorrowProjection (p.sv_id, p.proj_ty))
      method! visit_loan_content () lc =
        (match lc with
        | VSharedLoan (id, _) -> add (`ReaderLoan (PNone, id))
        | VMutLoan id -> add (`WriterLoan (PNone, id)));
        super#visit_loan_content () lc
      method! visit_borrow_content () bc =
        (match bc with
        | VSharedBorrow (id, sid) -> add (`Reader (PNone, id, sid))
        | VReservedMutBorrow (id, sid) -> add (`Reserved (id, sid))
        | VMutBorrow (id, _) -> add (`Writer (PNone, id)));
        super#visit_borrow_content () bc
      method! visit_aproj () p =
        (match p with
        | AProjLoans {proj; _} -> add (`LoanProjection (proj.sv_id, proj.proj_ty))
        | AProjBorrows {proj; _} -> add (`BorrowProjection (proj.sv_id, proj.proj_ty))
        | _ -> ());
        super#visit_aproj () p
    end in
    List.iter (visitor#visit_tavalue ()) a.avalues;
    List.rev !rows
  in
  emit 9 [List.map input expected; List.map value actual;
    identities incoming; identities outgoing;
    List.concat_map facts incoming; List.concat_map facts outgoing;
    shapes incoming; shapes outgoing]

(* One journal per match attempt. Probe the operands before matching, not
   the assignments made by the substitution tables. Backtracking restores
   the recorded obligations along with the speculative candidate. *)
type journal = {
  enabled : bool;
  atom : tvalue -> int;
  mutable facts : (int * int * int) list;
}

let journal enabled = { enabled; atom = intern (); facts = [] }

let pair j kind id x y =
  if j.enabled then j.facts <- (kind, id x, id y) :: j.facts

let value_pair j ~source sid v =
  if j.enabled then
    j.facts <- ((if source then 6 else 7), SymbolicValueId.to_int sid, j.atom v)
      :: j.facts

let owner_pair j (a : abs) (b : abs) =
  if j.enabled then (
    let pairs kind id xs ys =
      if List.length xs = List.length ys then List.iter2 (pair j kind id) xs ys
    in
    pair j 4 AbsId.to_int a.abs_id b.abs_id;
    pairs 4 AbsId.to_int (AbsId.Set.elements a.parents) (AbsId.Set.elements b.parents);
    let regions (x : abs) =
      RegionId.Set.elements (TypesUtils.region_set_get_region_ids x.regions.owned)
    in
    pairs 0 RegionId.to_int (regions a) (regions b))

let mapping j equiv (fixed : InterpUtils.ids_sets) regions borrows loans both
    owners symbols values =
  let buf = Buffer.create 256 in
  Printf.bprintf buf "mapping %d" (Bool.to_int equiv);
  let row tag kind x y =
    Printf.bprintf buf " %d %d %d %d" tag kind x y
  in
  let seed kind id fixed = List.iter (fun x -> row 0 kind (id x) 0) fixed in
  seed 0 RegionId.to_int (RegionId.Set.elements fixed.rids);
  seed 1 BorrowId.to_int (BorrowId.Set.elements fixed.borrow_ids);
  seed 2 BorrowId.to_int (BorrowId.Set.elements fixed.loan_ids);
  seed 3 BorrowId.to_int (BorrowId.Set.elements fixed.blids);
  seed 4 AbsId.to_int (AbsId.Set.elements fixed.aids);
  seed 5 SymbolicValueId.to_int (SymbolicValueId.Set.elements fixed.sids);
  List.iter (fun (kind, x, y) -> row 1 kind x y) j.facts;
  let result kind id pairs =
    List.iter (fun (x,y) -> row 2 kind (id x) (id y)) pairs
  in
  result 0 RegionId.to_int (RegionId.InjSubst.bindings regions);
  result 1 BorrowId.to_int (BorrowId.InjSubst.bindings borrows);
  result 2 BorrowId.to_int (BorrowId.InjSubst.bindings loans);
  result 3 BorrowId.to_int (BorrowId.InjSubst.bindings both);
  result 4 AbsId.to_int (AbsId.InjSubst.bindings owners);
  result 5 SymbolicValueId.to_int (SymbolicValueId.InjSubst.bindings symbols);
  SymbolicValueId.Map.iter (fun x y -> row 2 6 (SymbolicValueId.to_int x) (j.atom y)) values;
  TransferGraph.emit (Buffer.contents buf)
