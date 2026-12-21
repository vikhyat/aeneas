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

(* Projection input is a postorder tree with the unfiltered regions of
   every node. Output is a separate preorder stream. Labels are interned
   per projection, including the exact payload of an ignored node. *)
open Types

let variant = function None -> 0 | Some v -> VariantId.to_int v + 1

let regions_of_type region infos ty =
  let refs = ref RegionSet.empty and muts = ref RegionSet.empty in
  let add r = refs := RegionSet.add r !refs in
  let mut r = muts := RegionSet.add r !muts in
  let visitor = object
    inherit [_] iter_ty as super
    method! visit_region () r = add r
    method! visit_TRef () r ty kind =
      if kind = RMut then mut r;
      super#visit_TRef () r ty kind
    method! visit_TAdt () tref =
      (match tref.builtin with
       | Some _ -> ()
       | None ->
           let info : TypesAnalysis.type_decl_info = TypeDeclId.TreeMap.find tref.id infos in
           if info.borrows_info.contains_static then add RStatic;
           if info.borrows_info.contains_static_mut then mut RStatic;
           RegionId.iteri (fun i r ->
             if RegionId.Set.mem i info.mut_regions then mut r) tref.generics.regions);
      super#visit_TAdt () tref
  end in
  visitor#visit_ty () ty;
  List.map (fun r -> 2 * region r + Bool.to_int (RegionSet.mem r !muts))
    (RegionSet.elements !refs)

let projection span (ctx : Contexts.eval_ctx) owned input ty mode =
  (* Use the same region equality as the input set. An erased or
     bound region in a nested type is distinct from a free region. *)
  let region = labels () in
  let types = labels () and values = labels () in
  let text = Buffer.create 128 in
  Buffer.add_string text "projection";
  let row xs =
    Buffer.add_string text " 0";
    List.iter (fun x -> Printf.bprintf text " %d" (x + 1)) xs
  in
  row (mode :: List.map region (RegionSet.elements owned));
  let rec source (v : tvalue) ty =
    let node k x y n =
      row (k :: types ty :: values v :: x :: y :: n ::
           regions_of_type region ctx.type_ctx.type_infos ty)
    in
    match v.value, ty with
    | VSymbolic s, _ -> node 1 (SymbolicValueId.to_int s.sv_id) 0 0
    | VAdt a, TAdt tref ->
        let fields = Contexts.ctx_adt_get_instantiated_field_types span ctx tref a.variant_id in
        List.iter2 source a.fields fields;
        node 2 (variant a.variant_id) 0 (List.length fields)
    | VAdt a, TArray (t, _, _) ->
        List.iter (fun v -> source v t) a.fields;
        node 2 (variant a.variant_id) 0 (List.length a.fields)
    | VBorrow (VMutBorrow (b, child)), TRef (r, t, RMut) ->
        source child t;
        node 3 (id b) (region r) 1
    | VBorrow (VSharedBorrow (b, s)), TRef (r, _, RShared) ->
        row (4 :: types ty :: values v :: id b :: SharedBorrowId.to_int s :: 0 ::
             region r :: regions_of_type region ctx.type_ctx.type_infos ty)
    | _ -> node 0 0 0 0
  in
  source input ty;
  row [];
  let rec abstract (v : tavalue) =
    let t = types v.ty in
    match v.value with
    | AIgnored (Some x) -> row [0; t; values x]
    | ASymbolic (PNone, AProjBorrows { proj; loans = [] }) ->
        row [1; t; SymbolicValueId.to_int proj.sv_id; types proj.proj_ty]
    | AAdt a when a.borrow_proj ->
        row [2; t; variant a.variant_id; List.length a.fields]; List.iter abstract a.fields
    | ABorrow (AMutBorrow (PNone, b, x)) -> row [3; t; id b]; abstract x
    | ABorrow (ASharedBorrow (PNone, b, s)) -> row [4; t; id b; SharedBorrowId.to_int s]
    | ABorrow (AIgnoredMutBorrow (b, x)) ->
        row [5; t; Option.fold ~none:0 ~some:(fun i -> 1 + id i) b]; abstract x
    | ABorrow (AProjSharedBorrow _) -> row [6; t]
    | _ -> row [7; t]
  in
  let rec expression (v : tevalue) =
    let t = types v.ty in
    match v.value with
    | EIgnored (Some (_, x)) -> row [0; t; values x]
    | ESymbolic (PNone, EProjBorrows { proj; loans = [] }) ->
        row [1; t; SymbolicValueId.to_int proj.sv_id; types proj.proj_ty]
    | EAdt a when a.borrow_proj ->
        row [2; t; variant a.variant_id; List.length a.fields]; List.iter expression a.fields
    | EBorrow (EMutBorrow (PNone, b, x)) -> row [3; t; id b]; expression x
    | EBorrow (EIgnoredMutBorrow (b, x)) ->
        row [5; t; Option.fold ~none:0 ~some:(fun i -> 1 + id i) b]; expression x
    | _ -> row [7; t]
  in
  fun output ->
    (match output with `A a -> abstract a | `E e -> expression e);
    TransferGraph.emit (Buffer.contents text)
