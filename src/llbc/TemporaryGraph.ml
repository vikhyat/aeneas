(** Recover inserted storage deaths by aligning the two bodies. Emit all
    occurrence positions for each affected local, including nested handlers.
    Rebuilding the original tree checks that no other edits slipped in. *)
open Types
open Expressions
open LlbcAst


let write directory (_ : crate) (before : fun_decl) (after : fun_decl) =
  let unsupported () = failwith "Unexpected reference temporary rewrite" in
  let body (f : fun_decl) = match f.body with
    | StructuredBody b -> b | _ -> unsupported ()
  in
  let original = body before and updated = body after in
  let blocks = Queue.create () and sites = ref [] in
  let occurrences = Hashtbl.create 32 in
  let count = ref 0 in
  let scan = object
    inherit [_] map_statement_base as super
    method! visit_block () b =
      incr count;
      let block = !count in
      Queue.add (block, b.statements) blocks;
      List.iteri (fun pos (st : statement) ->
        let locals = object
          inherit [_] iter_statement
          method! visit_block () _ = ()
          method! visit_local_id () id =
            let kind = match st.kind with
              | Assign ({kind = PlaceLocal i; _}, _)
              | Call (_, {kind = PlaceLocal i; _}, _) when i = id -> 1
              | Assign (_, Use ((Read {kind = PlaceLocal i; _}
                      | Copy ({kind = PlaceLocal i; _}, _)), _))
              | Assign (_, RvRef ({kind = PlaceProjection (
                   {kind = PlaceLocal i; _}, Deref); _}, BShared, _))
                when i = id -> 2
              | _ -> 3
            in
            Hashtbl.add occurrences id (block, pos, kind)
        end in
        match st.kind with
        | StorageDead _ | StorageLive _ -> ()
        | _ -> locals#visit_statement () st) b.statements;
      super#visit_block () b
  end in
  ignore (scan#visit_block () original.body);
  let restore = object
    inherit [_] map_statement_base as super
    method! visit_block () b =
      let block, src = Queue.take blocks in
      let rec align pos acc (xs : statement list) (ys : statement list) =
        match xs, ys with
        | [], [] -> List.rev acc
        | _, ({kind = StorageDead id; _} as y) :: rest
          when (match xs with x :: _ -> x <> y | [] -> true) ->
            sites := (id, block, pos) :: !sites;
            align pos acc xs rest
        | _ :: tail, y :: rest -> align (pos + 1) (y :: acc) tail rest
        | _ -> unsupported ()
      in
      super#visit_block () {b with statements = align 0 [] src b.statements}
  end in
  let rebuilt = restore#visit_block () updated.body in
  if !sites = [] || not (Queue.is_empty blocks)
    || {after with body = StructuredBody {updated with body = rebuilt}} <> before
  then unsupported ();
  let name = Printf.sprintf "temporary-%d.cfg" (FunDeclId.to_int before.def_id) in
  Out_channel.with_open_text (Filename.concat directory name) (fun ch ->
    List.iter (fun (id, block, pos) ->
      let i = LocalId.to_int id in
      let local = List.nth original.locals.locals i in
      if local.index <> id then unsupported ();
      let shared = match local.local_ty with TRef (_, _, RShared) -> 1 | _ -> 0 in
      Printf.fprintf ch "%d %d %d %d %d" original.locals.arg_count i shared block pos;
      List.iter (fun (b, n, k) -> Printf.fprintf ch " %d %d %d" b n k)
        (List.rev (Hashtbl.find_all occurrences id));
      output_char ch '\n') (List.rev !sites))
