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
    let redirect ?(assignments = []) depth span target =
      let action = (target, assignments) in
      let place =
        match List.assoc_opt action !exits with
        | Some p -> p
        | None ->
            let p = fresh span in
            exits := (action, p) :: !exits;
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
          (* A literal written only on an escaping edge may be
             uninitialized on every other edge. Keep it with that exit
             when lifting the dispatch out of the loop. Only a direct
             scalar store can move without carrying a value or a loan. *)
          let rec walk acc = function
            | ( { kind = Assign ({ kind = PlaceLocal _; ty = (TScalar _ as ty) },
                                Use (Constant { kind = (CBool _ | CInteger _ | CChar _ | CFloat _);
                                                ty = rhs }, _)); _ } as store )
              :: { kind = Break n; span; _ } :: tail when n > depth && ty = rhs ->
                let exit = redirect ~assignments:[store] depth span (Break (n - depth - 1)) in
                walk (List.rev_append exit acc) tail
            | s :: tail -> walk (List.rev_append (update s) acc) tail
            | [] -> List.rev acc
          in
          { b with statements = walk [] b.statements }
      end
    in
    let loop = rewrite#visit_block 0 loop in
    let span = st.span in
    let dispatch ((kind, assignments), place) =
      let block statements = { span; block_id = BlockId.zero; statements } in
      let data =
        { scrutinee = SwitchValue (Move place);
          branches = [flag true, BranchId.zero; flag false, BranchId.of_int 1];
          fallback = None }
      in
      stmt span (Switch (data, [block (assignments @ [stmt span kind]); block []]))
    in
    List.map (fun (_, p) -> set span p false) !exits
    @ ({ st with kind = Loop loop } :: List.map dispatch !exits)
  in
  (* A linear continuation with one incoming edge belongs on that
     edge. Otherwise joining all loop exits first can discard a value
     initialized only on the path which actually runs the continuation. *)
  let sink_tail loop tail =
    (* Stop at the first cleanup. Retiring a live local before the
       exit is dispatched can lose it on the other paths. *)
    let rec split acc = function
      | ({ kind = (Loop _ | Switch _ | Break _ | Continue _ | Return
                   | Drop _); _ } :: _) as rest -> (List.rev acc, rest)
      | st :: rest -> split (st :: acc) rest
      | [] -> (List.rev acc, [])
    in
    let prefix, rest = split [] tail in
    let count = ref 0 and escapes = ref false in
    let scan = object
      inherit [_] iter_statement as super
      method! visit_Loop d b = super#visit_Loop (d + 1) b
      method! visit_Break d n =
        if n = d then incr count else if n > d then escapes := true
      method! visit_Continue d n = if n > d then escapes := true
      method! visit_Return _ = escapes := true
    end in
    (* Leave simple assignments outside, avoiding extra loop outputs
       when there is no call consuming a path-local borrow. *)
    if List.exists (fun (st : statement) ->
      match st.kind with Call _ -> true | _ -> false) prefix then
      scan#visit_block 0 loop;
    if !count <> 1 || not !escapes then (loop, tail)
    else
      let sink = object (self)
        inherit [_] map_statement_base as super
        method! visit_Loop d b = super#visit_Loop (d + 1) b
        method! visit_block d b =
          let update (st : statement) =
            match st.kind with
            | Break n when n = d -> prefix @ [st]
            | _ -> [self#visit_statement d st]
          in
          { b with statements = List.concat_map update b.statements }
      end in
      (sink#visit_block 0 loop, rest)
  in
  (* A branch that cannot reach this loop's back edge is a continuation,
     even if the structured input nests a later loop inside it. Rebuild
     its forward labels and cleanup suffixes outside the fixed point. *)
  let split_exit (st : statement) (loop : block) =
    let tail = ref None in
    let rec trim = function
      | [] -> []
      | ({ kind = (Break _ | Continue _ | Return); _ } as s) :: _ -> [s]
      | s :: ss -> s :: trim ss
    in
    let has_exit_work ~include_returns body =
      let scan = object
        inherit [_] iter_statement as super
        method! visit_Return () = if include_returns then raise Utils.Found
        method! visit_Loop () b =
          if is_forward_label b then super#visit_Loop () b else raise Utils.Found
      end in
      try scan#visit_block () body; false with Utils.Found -> true
    in
    let rec walk ~prefer_loop depth wrap (b : block) =
      let rec visit = function
        | [] -> []
        | s :: ss when Option.is_some !tail -> s :: ss
        | (s :: ss as all) ->
            let suffix = trim all in
            let candidate = wrap suffix in
            (* Prefer a real loop which this split actually removes. A loop in
               a reconstructed parent suffix would still be in the original
               body, even if this branch returns before reaching it. *)
            let useful () =
              if prefer_loop then
                has_exit_work ~include_returns:false { b with statements = suffix }
              else has_exit_work ~include_returns:true candidate
            in
            if is_forward_label candidate && useful () then (
              let p = fresh st.span in
              tail := Some (p, candidate);
              [set s.span p true; stmt s.span (Break depth)])
            else
              let s = match s.kind with
                | Switch (data, branches) ->
                    let cont xs = wrap (trim (xs @ ss)) in
                    { s with kind = Switch (data, List.map (walk ~prefer_loop depth cont) branches) }
                | Loop child when is_forward_label child ->
                    let cont xs =
                      wrap ({ s with kind = Loop { child with statements = xs } } :: trim ss)
                    in
                    { s with kind = Loop (walk ~prefer_loop (depth + 1) cont child) }
                | _ -> s
              in
              s :: visit ss
      in
      { b with statements = visit b.statements }
    in
    let split ~prefer_loop =
      walk ~prefer_loop 0 (fun statements -> {loop with statements}) loop
    in
    let loop =
      if has_exit_work ~include_returns:false loop then
        let result = split ~prefer_loop:true in
        if Option.is_some !tail then result else split ~prefer_loop:false
      else split ~prefer_loop:false
    in
    match !tail with
    | None -> lower st loop
    | Some (p, continuation) ->
        let block statements = { span = st.span; block_id = BlockId.zero; statements } in
        let data =
          { scrutinee = SwitchValue (Move p);
            branches = [flag true, BranchId.zero; flag false, BranchId.of_int 1];
            fallback = None }
        in
        set st.span p false :: lower st loop @
          [stmt st.span (Switch (data, [block [stmt st.span (Loop continuation)]; block []]))]
  in
  let visitor =
    object (self)
      inherit [_] map_statement_base
      method! visit_block () b =
        let rec update = function
          | [] -> []
          | st :: rest ->
              let st = self#visit_statement () st in
              match st.kind with
              | Loop loop when not (is_forward_label loop) ->
                  let loop, rest = sink_tail loop rest in
                  split_exit st loop @ update rest
              | _ -> st :: update rest
        in
        { b with statements = update b.statements }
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
