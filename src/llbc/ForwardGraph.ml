(** Export consuming calls for a separate ownership check. Preserve every
    operand identity, including projections, by interning complete operands.
    Reject any change outside calls, including rewritten destinations. *)
open Types
open Expressions
open LlbcAst

let once = NameMatcher.parse_pattern "core::ops::function::FnOnce"
let unsupported () = failwith "Unsupported consuming call certificate"
let local = LocalId.to_int
let list f xs = "[" ^ String.concat ", " (List.map f xs) ^ "]"

let intern () =
  let tbl = Hashtbl.create 8 in
  fun x ->
    match Hashtbl.find_opt tbl x with
    | Some n -> n
    | None ->
        let n = Hashtbl.length tbl in
        Hashtbl.add tbl x n;
        n

let write_site (crate : crate) ch (source : call) (target : call) =
  let fmt = Printf.sprintf in
  let operand = intern () and clause = intern () and method_id = intern () in
  let generic = intern () in
  let tidy (s : statement) =
    match s.kind with
    | StorageDead i -> fmt ".dead %d" (local i)
    | Drop ({kind = PlaceLocal i; _}, _, Conditional, _) ->
        fmt ".drop %d" (local i)
    | UnwindResume -> ".resume"
    | _ -> unsupported ()
  in
  let step (s : statement) =
    match s.kind with
    | StorageLive i -> fmt ".live %d" (local i)
    | Assign ({kind = PlaceLocal dst; _}, Use (Move {kind = PlaceLocal src; _}, _)) ->
        fmt ".move %d %d" (local src) (local dst)
    | Assign ({kind = PlaceLocal i; ty}, Aggregate (AggregatedAdt (_, None, None), []))
      when Charon.TypesUtils.ty_is_unit ty -> fmt ".unit %d" (local i)
    | Call ({func = FnOpRegular {kind = TraitMethod
               ({kind = Clause (Free c, _); trait_decl_ref}, meth); _};
             args = [Move {kind = PlaceLocal x; _}; Move {kind = PlaceLocal y; _}];
             safety = Inherit}, {kind = PlaceLocal d; _}, unwind) ->
        fmt ".invoke %d %d %d %d %d %d %s" (clause c)
          (TraitDeclId.to_int trait_decl_ref.id) (method_id meth) (local x)
          (local y) (local d) (list tidy unwind.statements)
    | Return -> ".ret"
    | _ -> tidy s
  in
  match source, target with
  | {func = FnOpRegular {kind = Fun fid; generics = {types = [TAdt closure];
      trait_refs = [{binder_value = {kind = TraitImpl inst; _};
                     binder_regions = []; outlives = []}]; _}};
      args = [Move _ as original]; safety = Inherit},
    {func = FnOpRegular {kind = Fun callee; generics};
     args = [(Move _ as actual); Constant u]; safety = Inherit}
    when u = ExpressionsUtils.mk_unit_const ->
      let wrapper = FunDeclId.Map.find fid crate.fun_decls in
      let impl = TraitImplId.Map.find inst.id crate.trait_impls in
      let td = TraitDeclId.Map.find impl.impl_trait.id crate.trait_decls in
      let body = match wrapper.body with StructuredBody b -> b | _ -> unsupported () in
      let c = match wrapper.generics.trait_clauses with
        | [c] -> c.clause_id | _ -> unsupported () in
      let decl = TypeDeclId.Map.find closure.id crate.type_decls in
      (match decl.src with ClosureType _ -> () | _ -> unsupported ());
      if not (ExtractName.match_name crate once td.item_meta.name) then unsupported ();
      let self = match FunDeclId.Map.find callee crate.fun_decls with
        | {body = StructuredBody _; signature = {inputs = [TAdt self; unit]; _}; _}
          when Charon.TypesUtils.ty_is_unit unit -> self.id
        | _ -> unsupported () in
      let subst =
        [%add_loc] Substitute.make_subst_from_generics (Some wrapper.item_meta.span)
          impl.generics inst.generics (TraitImpl inst)
      in
      let methods =
        TraitMethodId.Map.fold (fun k (m : fun_decl_ref binder) acc ->
          if m.binder_params <> Charon.TypesUtils.empty_generic_params then acc
          else
            let g = Substitute.generic_args_substitute subst m.binder_value.generics in
            fmt "(%d, %d, %d)" (method_id k) (FunDeclId.to_int m.binder_value.id)
              (generic g) :: acc) impl.methods []
      in
      Printf.fprintf ch
        "%d %d %d %s %s %d %d %d %d %d %d\n"
        body.locals.arg_count (clause c) (TraitDeclId.to_int impl.impl_trait.id)
        (list Fun.id methods) (list step body.body.statements)
        (operand original) (operand actual) (TypeDeclId.to_int closure.id)
        (TypeDeclId.to_int self) (FunDeclId.to_int callee) (generic generics)
  | _ -> unsupported ()

let write directory (crate : crate) (before : fun_decl) (after : fun_decl) =
  if before <> after then (
    let calls = Queue.create () in
    let collect = object
      inherit [_] iter_statement as super
      method! visit_Call () call dest unwind =
        Queue.add call calls;
        super#visit_Call () call dest unwind
    end in
    let changed = ref [] in
    let restore = object
      inherit [_] map_statement_base as super
      method! visit_Call () call dest unwind =
        let old = Queue.take calls in
        if old <> call then changed := (old, call) :: !changed;
        super#visit_Call () old dest unwind
    end in
    let body (f : fun_decl) = match f.body with StructuredBody b -> b | _ -> unsupported () in
    collect#visit_block () (body before).body;
    let updated = body after in
    let reconstructed = restore#visit_block () updated.body in
    if not (Queue.is_empty calls) || !changed = [] ||
       {after with body = StructuredBody {updated with body = reconstructed}} <> before
    then unsupported ();
    let name = Printf.sprintf "forward-%d.cfg" (FunDeclId.to_int before.def_id) in
    Out_channel.with_open_text (Filename.concat directory name) (fun ch ->
      List.iter (fun (a,b) -> write_site crate ch a b) (List.rev !changed)))
