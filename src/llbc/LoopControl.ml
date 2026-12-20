open Types
open Expressions
open LlbcAst

(* A forward label is encoded by Charon as a loop with a final break and
   no back edge. A continue in an inner loop can target this very loop. *)
let is_forward_label (block : block) =
  let visitor =
    object (self)
      inherit [_] iter_statement
      method! visit_Loop depth body = self#visit_block (depth + 1) body

      method! visit_Continue depth i =
        if i = depth then raise Utils.Found
    end
  in
  try
    visitor#visit_block 0 block;
    true
  with Utils.Found -> false

(* Lower exits through real loops from the inside out. A loop exports a
   boolean for each distinct escaping destination. Set the flag before
   leaving the loop, and resume that exit immediately after the loop.
   Forward labels pass the exit through without joining unrelated states. *)
let lower_outer_exits (body : expr_body) =
  let locals = ref [] in
  let _, gen = LocalId.mk_stateful_generator_starting_at_id
      (LocalId.of_int (List.length body.locals.locals)) in
  let ty = TScalar TBool in
  let fresh span =
    let index = gen () in
    locals := { index; local_ty = ty; name = None; span; is_mutable = true;
                borrowck_constraints = []; drop_flag_for = None } :: !locals;
    { kind = PlaceLocal index; ty }
  in
  let stmt span kind : statement =
    { span; statement_id = StatementId.zero; kind; comments_before = [] }
  in
  let flag value : constant_expr = { kind = CBool value; ty } in
  let set span place v =
    stmt span (Assign (place, Use (Constant (flag v), NoRetag)))
  in
  let lower (st : statement) loop =
    let exits = ref [] in
    let redirect depth span target =
      let place =
        match List.assoc_opt target !exits with
        | Some p -> p
        | None ->
            let p = fresh span in
            exits := (target, p) :: !exits;
            p
      in
      [ set span place true; stmt span (Break depth) ]
    in
    let rewrite =
      object (self)
        inherit [_] map_statement_base as super
        method! visit_Loop depth b = super#visit_Loop (depth + 1) b
        method! visit_block depth b =
          let update (s : statement) =
            match s.kind with
            | Break n when n > depth -> redirect depth s.span (Break (n - depth - 1))
            | Continue n when n > depth -> redirect depth s.span (Continue (n - depth - 1))
            | Return -> redirect depth s.span Return
            | _ -> [ self#visit_statement depth s ]
          in
          { b with statements = List.concat_map update b.statements }
      end
    in
    let loop = rewrite#visit_block 0 loop in
    let span = st.span in
    let dispatch (kind, place) =
      let block statements = { span; block_id = BlockId.zero; statements } in
      let data =
        { scrutinee = SwitchValue (Move place);
          branches = [flag true, BranchId.zero; flag false, BranchId.of_int 1];
          fallback = None }
      in
      stmt span (Switch (data, [block [stmt span kind]; block []]))
    in
    List.map (fun (_, p) -> set span p false) !exits
    @ ({ st with kind = Loop loop } :: List.map dispatch !exits)
  in
  let visitor =
    object (self)
      inherit [_] map_statement_base
      method! visit_block () b =
        let update st =
          let st = self#visit_statement () st in
          match st.kind with
          | Loop loop when not (is_forward_label loop) -> lower st loop
          | _ -> [st]
        in
        { b with statements = List.concat_map update b.statements }
    end
  in
  let block = visitor#visit_block () body.body in
  { body with body = block;
    locals = { body.locals with locals = body.locals.locals @ List.rev !locals } }

let has_outer_exit block =
  let visitor =
    object
      inherit [_] iter_statement as super
      method! visit_Loop enclosing b =
        super#visit_Loop (b :: enclosing) b
      method! visit_Return enclosing =
        match enclosing with
        | [] -> ()
        | [loop] when not (is_forward_label loop) -> ()
        | _ -> raise Utils.Found
      method! visit_Break _ n = if n > 0 then raise Utils.Found
      method! visit_Continue _ n = if n > 0 then raise Utils.Found
    end
  in
  try visitor#visit_block [] block; false with Utils.Found -> true
