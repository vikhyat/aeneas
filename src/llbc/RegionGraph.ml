(** Record output-lifetime rewrites of by-value closures. The body is
    identical on both sides. This exports only its straight-line normal
    path and the formal signature of each call, not callee implementations
    or unwind paths. Region 0 means no explicit reference in the type.
    Region i is encoded as 2i+1 for shared and 2i+2 for mutable. *)
open Types
open Expressions
open LlbcAst


let write directory (crate : crate) (before : fun_decl) (after : fun_decl) =
  if before.signature.output <> after.signature.output then (
    let unsupported what =
      failwith (Printf.sprintf "Region graph %d: %s" (FunDeclId.to_int before.def_id) what)
    in
    let original = { after.signature with output = before.signature.output } in
    if before <> { after with signature = original }
       || TypesUtils.ty_erase_regions before.signature.output <>
          TypesUtils.ty_erase_regions after.signature.output then
      unsupported "changed more than return regions";
    if before.generics.outlives <> [] then unsupported "closure predicates";
    let region ty =
      let found = ref None in
      let visit = object (self)
        inherit [_] iter_ty
        method! visit_region () _ = unsupported "non-reference region"
        method! visit_TRef () r inner k =
          (match !found, r with
           | None, RVar (Free id) ->
               found := Some (2 * RegionId.to_int id + (if k = RShared then 1 else 2))
           | _ -> unsupported "expected at most one free reference per input or output");
          self#visit_ty () inner
      end in
      visit#visit_ty () ty;
      Option.value ~default:0 !found
    in
    let fields, args =
      match before.signature.inputs with
      | [TAdt { id; generics; builtin = None };
         TAdt { builtin = Some TTuple; generics = { types; _ }; _ }] ->
          let decl = TypeDeclId.Map.find id crate.type_decls in
          (match decl.src with ClosureType _ -> () | _ -> unsupported "not a closure");
          let fields = Substitute.type_decl_get_instantiated_variants_fields_types
            before.item_meta.span decl generics |> List.concat_map snd in
          (fields, types)
      | _ -> unsupported "expected owned closure and argument tuple"
    in
    let body =
      match before.body with
      | StructuredBody body when body.locals.arg_count = 2 -> body
      | _ -> unsupported "missing closure body"
    in
    let graph = Buffer.create 256 in
    let emit tag args =
      Printf.bprintf graph "%d" tag;
      List.iter (Printf.bprintf graph " %d") args;
      Buffer.add_char graph '\n'
    in
    let local = LocalId.to_int and field = FieldId.to_int in
    List.iteri (fun i v ->
        if local v.index <> i then unsupported "non-contiguous locals")
      body.locals.locals;
    emit 0 [List.length body.locals.locals];
    emit 1 (List.map region fields);
    emit 2 (List.map region args);
    emit 3 [region before.signature.output];
    emit 4 [region after.signature.output];
    let moved = function
      | Move { kind = PlaceLocal id; _ } when id <> LocalId.zero -> local id
      | _ -> unsupported "expected moved local"
    in
    let assignment d = function
      | Use (Copy ({ kind = PlaceLocal src; _ }, _), _) -> emit 7 [d; local src]
      | Use (Move { kind = PlaceLocal src; _ }, _) -> emit 8 [d; local src]
      | RvRef ({ kind = PlaceProjection ({ kind = PlaceLocal src; _ }, Deref); _ },
               BShared, _) -> emit 9 [d; local src]
      | RvRef ({ kind = PlaceGlobal _; _ }, BShared, _) -> emit 10 [d]
      | Aggregate (AggregatedAdt (_, _, None), operands) ->
          emit 11 (d :: List.map moved operands)
      | Use (Move { kind = PlaceProjection (
          { kind = PlaceLocal src; _ }, Field (None, i)); _ }, _) ->
          emit 14 [d; local src; field i]
      | RvRef ({ kind = PlaceProjection (
          { kind = PlaceProjection (
            { kind = PlaceLocal src; _ }, Field (None, i)); _ },
          Deref); _ }, BShared, _) ->
          emit 15 [d; local src; field i]
      | Use (Copy ({ kind = PlaceProjection (
          { kind = PlaceLocal src; _ }, Field (None, i)); ty }, _), _) ->
          let flag = match ty with
            | TRef (_, _, RShared) -> 1
            | _ when not (TypesUtils.ty_has_regions_in_pred_aux None (fun _ -> true) ty) -> 0
            | _ -> unsupported "nested field reference"
          in
          emit 16 [d; local src; field i; flag]
      | RvRef ({ kind = PlaceProjection (
          { kind = PlaceProjection ({ kind = PlaceLocal src; _ }, Deref); _ },
          Field (None, i)); _ }, BShared, _) ->
          emit 17 [d; local src; field i]
      | _ -> unsupported "unmodeled assignment"
    in
    let instruction = function
      | StorageLive id -> emit 5 [local id]
      | StorageDead id -> emit 6 [local id]
      | Assign ({ kind = PlaceLocal dest; _ }, rhs) -> assignment (local dest) rhs
      | Call ({ func = FnOpRegular { kind = Fun fid; _ }; args; _ },
              { kind = PlaceLocal dest; _ }, _) ->
          let callee = FunDeclId.Map.find fid crate.fun_decls in
          let operands = List.map2 (fun ty arg ->
            [region ty; (match arg with Constant _ -> 0 | _ -> moved arg)])
            callee.signature.inputs args |> List.concat in
          emit 12 (local dest :: region callee.signature.output :: operands)
      | _ -> unsupported "unmodeled statement"
    in
    let rec normal = function
      | [] -> unsupported "no return"
      | ({ kind = Return; _ } : statement) :: _ -> emit 13 []
      | s :: rest -> instruction s.kind; normal rest
    in
    normal body.body.statements;
    let name = Printf.sprintf "region-%d.cfg" (FunDeclId.to_int before.def_id) in
    Out_channel.with_open_text (Filename.concat directory name)
      (fun out -> Buffer.output_buffer out graph))
