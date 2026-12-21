(** Observe concrete mutable write-back at environment bindings. Labels
    are per-event structural identities, shared by both snapshots. A path
    step is a mutable dereference (0), shared loan (1), or field (2+i).
    Neither shared writes nor abstract projections have this layout. *)
open Values

let id = BorrowId.to_int

let labels () =
  let table = Hashtbl.create 8 in
  fun value ->
    match Hashtbl.find_opt table value with
    | Some n -> n
    | None ->
        let n = 1 + Hashtbl.length table in
        Hashtbl.add table value n;
        n

let loan (v : tvalue) =
  match v.value with VLoan (VMutLoan l) -> 1 + id l | _ -> 0

let locations root_id env =
  let rows = ref [] in
  let rec visit root path (v : tvalue) =
    match v.value with
    | VLoan (VMutLoan _) -> rows := (root, List.rev path) :: !rows
    | VLoan (VSharedLoan (_, child)) -> visit root (1 :: path) child
    | VBorrow (VMutBorrow (_, child)) -> visit root (0 :: path) child
    | VAdt a -> List.iteri (fun i -> visit root ((2 + i) :: path)) a.fields
    | _ -> ()
  in
  let roots = Hashtbl.create 32 in
  let add key value =
    let root = root_id key in
    Hashtbl.add roots root value;
    visit root [] value
  in
  List.iteri (fun i -> function
    | EBinding (binder, value) -> add (i, `Binding binder) value
    | EAbs abs ->
        (* A shared loan can contain a concrete value inside an abstraction.
           Number the outermost concrete roots in structural order. *)
        let n = ref 0 in
        let visitor = object
          inherit [_] iter_abs
          method! visit_tvalue () value =
            add (i, `Inside (abs.abs_id, !n)) value;
            incr n
        end in
        visitor#visit_abs () abs
    | EFrame -> ()) env;
  let lookup (root, path) =
    List.fold_left (fun (v : tvalue) step ->
      match step, v.value with
      | 0, VBorrow (VMutBorrow (_, child))
      | 1, VLoan (VSharedLoan (_, child)) -> child
      | n, VAdt a when n >= 2 -> List.nth a.fields (n - 2)
      | _ -> failwith "Mutable owner path disappeared")
      (Hashtbl.find roots root) path
  in
  (List.rev !rows, lookup)

(* Observe the semantic owner and the optional expression-level copy
   separately. Within an abstraction, keep all active and ended mutable
   slots in visit order. Metadata is the typed value saved at the return
   site; projecting that value is a separate obligation. *)
let abstract_snapshot value_id env =
  let rows = ref [] in
  let add owner cls live meta =
    rows := meta :: live :: (2 * owner + cls) :: !rows
  in
  let visitor = object
    inherit [_] iter_abs as super
    method! visit_aloan_content owner lc =
      (match lc with
      | AMutLoan (_, bid, _) -> add owner 0 (1 + id bid) 0
      | AEndedMutLoan ended -> add owner 0 0 (value_id ended.given_back_meta)
      | _ -> ());
      super#visit_aloan_content owner lc
    method! visit_eloan_content owner lc =
      (match lc with
      | EMutLoan (_, bid, _) -> add owner 1 (1 + id bid) 0
      | EEndedMutLoan ended -> add owner 1 0 (value_id ended.given_back_meta)
      | _ -> ());
      super#visit_eloan_content owner lc
  end in
  List.iter (function
    | EAbs a -> visitor#visit_abs (AbsId.to_int a.abs_id) a
    | _ -> ()) env;
  List.rev !rows

let write kind request borrowed payload before after =
  let root_id = labels () and value_id = labels () in
  let old_paths, old_value = locations root_id before in
  let new_paths, new_value = locations root_id after in
  let text = Buffer.create 128 in
  let num n = Printf.bprintf text " %d" n in
  let snapshot paths get =
    num (List.length paths);
    List.iter (fun (root, path) ->
      let v = get (root, path) in
      num (loan v);
      num root;
      num (List.length path);
      List.iter num path;
      num (value_id v)) paths
  in
  let at_binding = List.exists (fun p -> loan (old_value p) = 1 + id borrowed) old_paths in
  Buffer.add_string text (if at_binding then "writeback" else "abstract");
  if not at_binding then num kind;
  num (id request);
  num (id borrowed);
  num (value_id payload);
  if at_binding then (
    snapshot old_paths old_value;
    (* Include the returned slot even though it no longer holds a loan.
       Also report any newly introduced loan at another location. *)
    let extra = List.filter (fun p -> not (List.mem p old_paths)) new_paths in
    snapshot (old_paths @ extra) new_value)
  else (
    let pre = abstract_snapshot value_id before in
    num (List.length pre);
    List.iter num pre;
    List.iter num (abstract_snapshot value_id after));
  TransferGraph.emit (Buffer.contents text)
