(** Export added or removed outlives predicates on owned nullary closures.
    The instruction stream describes the straight-line normal return path.
    It carries local numbers, field projections and operand order, leaving
    move validity, propagation of origins and comparison of edges to replay.
    Unwind paths are outside this check. *)
open Types
open Expressions
open LlbcAst

let into_vec = NameMatcher.parse_pattern "alloc::slice::{[@T]}::into_vec"

let write directory (crate : crate) (before : fun_decl) (after : fun_decl) =
  if before.generics.outlives <> after.generics.outlives then (
    let unsupported what =
      failwith (Printf.sprintf "Borrow graph %d: %s" (FunDeclId.to_int before.def_id) what)
    in
    let unchanged =
      { after with generics = { after.generics with outlives = before.generics.outlives } }
    in
    if before <> unchanged then unsupported "change outside outlives clauses";
    let region = function
      | RVar (Free r) when
          List.exists (fun (p : region_param) -> p.index = r) before.generics.regions ->
          RegionId.to_int r
      | _ -> unsupported "expected a declared free region"
    in
    let fields =
      match before.signature.inputs with
      | [TAdt { id; generics; builtin = None }; args] when Charon.TypesUtils.ty_is_unit args ->
          let decl = TypeDeclId.Map.find id crate.type_decls in
          (match decl.src with ClosureType _ -> () | _ -> unsupported "not a closure");
          Substitute.type_decl_get_instantiated_variants_fields_types
            before.item_meta.span decl generics
          |> List.concat_map snd
          |> List.map (function
              | TRef (r, TScalar _, RShared) -> region r
              | _ -> unsupported "expected direct shared scalar captures")
      | _ -> unsupported "expected an owned, nullary closure"
    in
    let body =
      match before.body with
      | StructuredBody body when body.locals.arg_count = 2 -> body
      | _ -> unsupported "missing closure body"
    in
    let graph = Buffer.create 256 in
    let emit tag args =
      Buffer.add_string graph tag;
      List.iter (Printf.bprintf graph " %d") args;
      Buffer.add_char graph '\n'
    in
    let signature tag (f : fun_decl) =
      let regions = ref RegionSet.empty in
      let visit = object
        inherit [_] iter_ty
        method! visit_region () r = regions := RegionSet.add r !regions
      end in
      visit#visit_ty () f.signature.output;
      (match RegionSet.elements !regions with
       | [r] -> emit tag [region r]
       | _ -> unsupported "expected one return region");
      List.iter (function
        | { binder_regions = []; outlives = []; binder_value = (long, short) } ->
            emit "edge" [region long; region short]
        | _ -> unsupported "higher-ranked region predicate") f.generics.outlives
    in
    List.iteri (fun i v ->
        if LocalId.to_int v.index <> i then unsupported "non-contiguous locals")
      body.locals.locals;
    emit "locals" [List.length body.locals.locals];
    emit "fields" fields;
    signature "before" before;
    signature "after" after;
    emit "body" [];
    let local = LocalId.to_int in
    let moved = function
      | Move { kind = PlaceLocal id; _ } -> local id
      | _ -> unsupported "expected moved local"
    in
    let instruction = function
      | StorageLive id -> emit "live" [local id]
      | StorageDead id -> emit "dead" [local id]
      | Assign ({ kind = PlaceLocal dest; _ }, rhs) ->
          let d = local dest in
          (match rhs with
           | RvRef ({ kind = PlaceProjection (
               { kind = PlaceProjection (
                 { kind = PlaceLocal state; _ }, Field (None, index)); _ },
               Deref); _ }, BShared, _) ->
               emit "borrow" [d; local state; FieldId.to_int index]
           | Use (arg, _) -> emit "move" [d; moved arg]
           | Aggregate (AggregatedArray _, args) -> emit "array" (d :: List.map moved args)
           | Aggregate (AggregatedAdt (_, None, None), args) ->
               emit "struct" (d :: List.map moved args)
           | UnaryOp (Cast (CastUnsize (_, MetaLength _, _)), arg) ->
               emit "unsize" [d; moved arg]
           | _ -> unsupported "unmodeled assignment")
      | Call ({ func = FnOpRegular { kind = Fun fid; _ }; args = [arg]; _ },
              { kind = PlaceLocal dest; _ }, _) ->
          let meta = (FunDeclId.Map.find fid crate.fun_decls).item_meta in
          let op =
            if meta.diagnostic_item = Some "box_new" then "box"
            else if ExtractName.match_name crate into_vec meta.name then "vec"
            else unsupported "unmodeled call"
          in
          emit op [local dest; moved arg]
      | _ -> unsupported "unmodeled control flow or statement"
    in
    let rec normal = function
      | [] -> unsupported "no return"
      | ({ kind = Return; _ } : statement) :: _ -> emit "return" []
      | s :: rest -> instruction s.kind; normal rest
    in
    normal body.body.statements;
    let name = Printf.sprintf "borrow-%d.cfg" (FunDeclId.to_int before.def_id) in
    Out_channel.with_open_text (Filename.concat directory name)
      (fun out -> Buffer.output_buffer out graph))
