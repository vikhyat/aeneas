(** Preserve the write-back of a consumed closure at a forwarding call.
    The generic FnOnce dictionary exposes only the return value. A direct
    call to the concrete closure method also returns its captured state. *)
open Types
open Expressions
open LlbcAst

let once = NameMatcher.parse_pattern "core::ops::function::FnOnce"

(* Only accept the straight-line body that moves its sole parameter into
   a nullary call and returns its result. A conditional drop of either moved
   local is inert on both the normal path and the unwind path. *)
let forwarded_method (body : expr_body) =
  let arg = LocalId.of_int 1 in
  let cleanup tmp (b : block) =
    List.for_all
      (fun (s : statement) ->
        match s.kind with
        | StorageDead _ | UnwindResume -> true
        | Drop ({ kind = PlaceLocal id; _ }, _, Conditional, _)
          when id = arg || id = tmp -> true
        | _ -> false)
      b.statements
  in
  let code =
    List.filter_map
      (fun (s : statement) ->
        match s.kind with StorageLive _ | StorageDead _ -> None | k -> Some k)
      body.body.statements
  in
  match code with
  | Assign ({ kind = PlaceLocal tmp; _ }, Use (Move { kind = PlaceLocal x; _ }, _))
    :: Assign ({ kind = PlaceLocal unit; ty },
         Aggregate (AggregatedAdt (_, None, None), []))
    :: Call ({ func = FnOpRegular { kind = TraitMethod
                   ({ kind = Clause (Free clause, _); trait_decl_ref }, meth); _ };
               args = [Move { kind = PlaceLocal y; _ }; Move { kind = PlaceLocal z; _ }];
               safety = Inherit },
             { kind = PlaceLocal dest; _ }, unwind)
    :: Drop ({ kind = PlaceLocal dropped; _ }, _, Conditional, _)
    :: Return :: ([] | [UnwindResume])
    when body.locals.arg_count = 1 && x = arg && tmp = y && unit = z
         && tmp <> unit && LocalId.to_int tmp > 1 && LocalId.to_int unit > 1
         && Charon.TypesUtils.ty_is_unit ty && dest = LocalId.zero && dropped = arg
         && cleanup tmp unwind ->
      Some (clause, trait_decl_ref.id, meth)
  | _ -> None

let direct (crate : crate) (call : call) =
  let ( let* ) = Option.bind in
  match call with
  | { func = FnOpRegular { kind = Fun fid;
        generics = { types = [TAdt closure];
          trait_refs = [{ binder_value = { kind = TraitImpl inst; _ };
                          binder_regions = []; outlives = [] }]; _ } };
      args = [Move _ as receiver]; safety = Inherit } ->
      let* decl = TypeDeclId.Map.find_opt closure.id crate.type_decls in
      let* () = match decl.src with ClosureType _ -> Some () | _ -> None in
      let* f = FunDeclId.Map.find_opt fid crate.fun_decls in
      let* body = match f.body with StructuredBody b -> Some b | _ -> None in
      let* clause, trait, meth = forwarded_method body in
      let* () = match f.generics.trait_clauses with
        | [c] when c.clause_id = clause -> Some ()
        | _ -> None
      in
      let* td = TraitDeclId.Map.find_opt trait crate.trait_decls in
      let* impl = TraitImplId.Map.find_opt inst.id crate.trait_impls in
      let* method_ = TraitMethodId.Map.find_opt meth impl.methods in
      if impl.impl_trait.id <> trait || method_.binder_params <> Charon.TypesUtils.empty_generic_params
         || not (ExtractName.match_name crate once td.item_meta.name)
      then None
      else
        let subst =
          [%add_loc] Substitute.make_subst_from_generics (Some f.item_meta.span)
            impl.generics inst.generics (TraitImpl inst)
        in
        let target = method_.binder_value in
        let* callee = FunDeclId.Map.find_opt target.id crate.fun_decls in
        let* () =
          match (callee.body, callee.signature.inputs) with
          | StructuredBody _, [TAdt self; unit]
            when self.id = closure.id && Charon.TypesUtils.ty_is_unit unit -> Some ()
          | _ -> None
        in
        let generics = Substitute.generic_args_substitute subst target.generics in
        Some { call with func = FnOpRegular { kind = Fun target.id; generics };
                         args = [receiver; Constant ExpressionsUtils.mk_unit_const] }
  | _ -> None

let rewrite (crate : crate) (f : fun_decl) =
  let visitor = object
    inherit [_] map_statement_base as super
    method! visit_Call env call dest unwind =
      let call = Option.value ~default:call (direct crate call) in
      super#visit_Call env call dest unwind
  end in
  match f.body with
  | StructuredBody b ->
      { f with body = StructuredBody { b with body = visitor#visit_block () b.body } }
  | _ -> f
