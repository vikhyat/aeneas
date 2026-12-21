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

(* The sole Return may follow a chain of labels. Split its incoming
   paths only when joining the loop exits would lose a result written
   on some paths but not others. Inspect the original control flow:
   lowering a child loop first would hide the link between its exit
   flag and the corresponding result. *)
let result_exits ~is_loop (loop : block) =
  let writes_result (s : statement) =
    match s.kind with
    | Assign ({ kind = PlaceLocal id; _ }, _)
    | Call (_, { kind = PlaceLocal id; _ }, _) -> id = LocalId.zero
    | _ -> false
  in
  let rec has_write (b : block) =
    List.exists
      (fun (s : statement) ->
        match s.kind with
        | Loop child -> has_write child
        | Switch (_, arms) -> List.exists has_write arms
        | _ -> writes_result s)
      b.statements
  in
  if not (has_write loop) then (true, false)
  else
    (* Track reachability without and with a result write, respectively.
       Calls write their destination only on their normal successor. *)
    let dead = (false, false) and initial = (true, false) in
    let union (a, b) (c, d) = (a || c, b || d) in
    let add dst paths = dst := union !dst paths in
    let exits = ref dead in
    let rec visit_loop labels incoming b =
      let breaks = ref dead and continues = ref dead in
      let visit paths =
        ignore (visit_block ((breaks, continues) :: labels) paths b)
      in
      visit incoming;
      (* With two possible states a back edge can add at most one new
         state to a reachable loop header. *)
      let header = union incoming !continues in
      if header <> incoming then visit header;
      !breaks
    and visit_block labels incoming (b : block) =
      let step paths (s : statement) =
        if paths = dead then dead
        else
          match s.kind with
          | Loop child -> visit_loop labels paths child
          | Switch (_, arms) ->
              List.fold_left
                (fun acc arm -> union acc (visit_block labels paths arm))
                dead arms
          | Break n | Continue n ->
              (* An outer continue, like an outer break, becomes an exit
                 from this loop. A local continue is a back edge. *)
              (match List.nth_opt labels n with
              | None -> add exits paths
              | Some (breaks, continues) ->
                  add (match s.kind with Break _ -> breaks | _ -> continues) paths);
              dead
          | Return -> add exits paths; dead
          | Panic _ | UnwindTerminate _ | UndefinedBehavior | UnwindResume -> dead
          | _ -> if writes_result s then (false, true) else paths
      in
      List.fold_left step incoming b.statements
    in
    let outgoing =
      if is_loop then visit_loop [] initial loop
      else visit_block [] initial loop
    in
    union outgoing !exits

let mixed_result_exits loop = result_exits ~is_loop:true loop = (true, true)

(* Lower exits through real loops from the inside out. A loop exports a
   boolean for each distinct escaping destination. Set the flag before
   leaving the loop, and resume that exit immediately after the loop.
   Forward labels pass the exit through without joining unrelated states. *)
let lower_outer_exits option_id (body : expr_body) =
  let locals = ref [] in
  let _, gen = LocalId.mk_stateful_generator_starting_at_id
      (LocalId.of_int (List.length body.locals.locals)) in
  let ty = TScalar TBool in
  let fresh ?(ty = ty) span =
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
            | Continue n when n > depth -> redirect depth s.span (Continue (n - depth - 1))
            | Return -> redirect depth s.span Return
            | _ -> [ self#visit_statement depth s ]
          in
          (* A literal written only on an escaping edge may be
             uninitialized on every other edge. Keep it with that exit
             when lifting the dispatch out of the loop. Only a direct
             scalar store can move without carrying a value or a loan. *)
          (* StorageDead must follow the same exit as the store.
             Moving it before the join kills locals on paths which
             continue in the enclosing loop. Never move a destructor. *)
          let rec cleanup acc = function
            | ({ kind = StorageDead _; _ } as dead) :: tail ->
                cleanup (dead :: acc) tail
            | rest -> (acc, rest)
          in
          let rec walk acc = function
            | ({ kind = Break n; span; _ } :: tail) when n > depth ->
                let assignments, acc = cleanup [] acc in
                let assignments, acc =
                  match acc with
                  | ( { kind = Assign ({ kind = PlaceLocal _; ty = (TScalar _ as ty) },
                                      Use (Constant { kind = (CBool _ | CInteger _ | CChar _ | CFloat _);
                                                      ty = rhs }, _)); _ } as store )
                    :: rest when ty = rhs -> (store :: assignments, rest)
                  | _ -> (assignments, acc)
                in
                let exit = redirect ~assignments depth span (Break (n - depth - 1)) in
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
      (* The prefix moves inside d+1 additional loops. Calls and
         assertions can contain cleanup blocks whose outward jumps
         still refer to labels surrounding the original prefix. *)
      let under_loops extra =
        let shift = object
          inherit [_] map_statement_base as super
          method! visit_Loop depth b = super#visit_Loop (depth + 1) b
          method! visit_Break depth n =
            Break (if n < depth then n else n + extra)
          method! visit_Continue depth n =
            Continue (if n < depth then n else n + extra)
        end in
        List.map (shift#visit_statement 0) prefix
      in
      let sink = object (self)
        inherit [_] map_statement_base as super
        method! visit_Loop d b = super#visit_Loop (d + 1) b
        method! visit_block d b =
          let update (st : statement) =
            match st.kind with
            | Break n when n = d -> under_loops (d + 1) @ [st]
            | _ -> [self#visit_statement d st]
          in
          { b with statements = List.concat_map update b.statements }
      end in
      (sink#visit_block 0 loop, rest)
  in
  (* A branch that cannot reach this loop's back edge is a continuation,
     even if the structured input nests a later loop inside it. Rebuild
     its forward labels and cleanup suffixes outside the fixed point. *)
  let split_exit ~mixed (st : statement) (loop : block) =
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
    (* Keep each non-repeating suffix intact, including the computation
       of any moved operands, drops and StorageDead statements. Rebuild
       the enclosing labels so jump depths remain unchanged. A suffix
       escaping a label cannot execute the statements after that label. *)
    let split_results () =
      let exception Unsupported in
      let leaves = ref [] in
      let reaches_label b =
        let scan =
          object
            inherit [_] iter_statement as super
            method! visit_Loop d b = super#visit_Loop (d + 1) b
            method! visit_Break d n = if n = d then raise Utils.Found
          end
        in
        try scan#visit_block 0 b; false with Utils.Found -> true
      in
      let rec walk labels wrap (b : block) =
        let depth = List.length labels in
        let rec visit = function
          | [] -> ((fun _ -> []), true)
          | (s :: ss as all) ->
              let candidate = wrap (trim all) in
              if is_forward_label candidate then (
                let index = List.length !leaves in
                leaves := candidate :: !leaves;
                let emit flags =
                  let exit = stmt s.span (Break depth) in
                  match List.nth_opt flags index with
                  | None -> [exit]
                  | Some flag -> [set s.span flag true; exit]
                in
                (emit, false))
              else
                let head, falls =
                  match s.kind with
                  | Switch (data, branches) ->
                      let cont xs =
                        match List.rev xs with
                        | { kind = Loop child; _ } :: _
                          when not (reaches_label child) -> wrap xs
                        | _ -> wrap (trim (xs @ ss))
                      in
                      let arms = List.map (walk labels cont) branches in
                      let emit flags =
                        let bs = List.map (fun (emit, _) -> emit flags) arms in
                        { s with kind = Switch (data, bs) }
                      in
                      (emit, List.exists snd arms)
                  | Loop child when is_forward_label child ->
                      let reaches = ref false in
                      let cont xs =
                        let child = { child with statements = xs } in
                        let rest = if reaches_label child then trim ss else [] in
                        wrap ({ s with kind = Loop child } :: rest)
                      in
                      let emit, falls = walk (reaches :: labels) cont child in
                      if falls then raise_notrace Unsupported;
                      ((fun flags -> { s with kind = Loop (emit flags) }), !reaches)
                  | Break n when n < depth ->
                      List.nth labels n := true;
                      ((fun _ -> s), false)
                  | Continue n when n = depth -> ((fun _ -> s), false)
                  | Break _ | Continue _ | Return -> raise_notrace Unsupported
                  | _ -> ((fun _ -> s), true)
                in
                if not falls then ((fun flags -> [head flags]), false)
                else
                  let rest, falls = visit ss in
                  ((fun flags -> head flags :: rest flags), falls)
        in
        let emit, falls = visit b.statements in
        ((fun flags -> { b with statements = emit flags }), falls)
      in
      try
        let emit, falls =
          walk [] (fun statements -> { loop with statements }) loop
        in
        (* Every path either continues or selects a leaf. Only then can
           the last leaf serve as the default, with no spurious path
           falling through the dispatch to an uninitialized return. *)
        match !leaves with
        | last :: (_ :: _ as others) when not falls ->
            let rest = List.rev others in
            let flags = List.map (fun _ -> fresh st.span) rest in
            let block s =
              { span = st.span; block_id = BlockId.zero; statements = [s] }
            in
            let dispatch next place body =
              let data =
                { scrutinee = SwitchValue (Move place);
                  branches = [flag true, BranchId.zero; flag false, BranchId.of_int 1];
                  fallback = None }
              in
              stmt st.span
                (Switch (data, [block (stmt st.span (Loop body)); block next]))
            in
            let exit =
              List.fold_left2 dispatch (stmt st.span (Loop last)) flags rest
            in
            Some (List.map (fun p -> set st.span p false) flags
                  @ [{ st with kind = Loop (emit flags) }; exit])
        | _ -> None
      with Unsupported -> None
    in
    let split ~prefer_loop =
      walk ~prefer_loop 0 (fun statements -> {loop with statements}) loop
    in
    match (if mixed then split_results () else None) with
    | Some statements -> statements
    | None ->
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
  (* A completed owned result can cross multiple loop exits. A join
     must distinguish an absent result from an initialized one. Keep
     the original write at its original position, then move its value
     into a tagged slot. Only use this for write-only return places. *)
  let result = List.hd body.locals.locals in
  (* The initial StorageLive may be inside forward labels. A second
     StorageLive on a back edge would invalidate a previously saved tag. *)
  let has_loop = ref false and writes = ref false in
  let scan = object (self)
    inherit [_] iter_statement as super
    method! visit_local_id _ id =
      if id = LocalId.zero then raise Utils.Found
    method! visit_Loop repeated b =
      let repeated = repeated || not (is_forward_label b) in
      if repeated then has_loop := true;
      self#visit_block repeated b
    method! visit_statement repeated s =
      match s.kind with
      | StorageLive id when id = LocalId.zero && not (repeated || !writes) -> ()
      | Assign ({kind = PlaceLocal id; _}, rhs) when id = LocalId.zero ->
          writes := true; self#visit_rvalue repeated rhs
      | Call (call, {kind = PlaceLocal id; _}, unwind) when id = LocalId.zero ->
          writes := true; self#visit_call repeated call; self#visit_block repeated unwind
      | _ -> super#visit_statement repeated s
  end in
  let can_pack =
    try
      scan#visit_block false body.body;
      !has_loop && !writes && result_exits ~is_loop:false body.body = (false, true)
    with Utils.Found -> false
  in
  let slot = match result.local_ty, option_id with
    | TAdt _, Some id when can_pack && TypesUtils.ty_no_regions result.local_ty ->
        let tref = { id; builtin = None;
          generics = Charon.TypesUtils.mk_generic_args_from_types [result.local_ty] } in
        Some (fresh ~ty:(TAdt tref) result.span, tref)
    | _ -> None
  in
  let pack block = match slot with
    | None -> block
    | Some (slot, tref) ->
        let none = VariantId.zero and some = VariantId.of_int 1 in
        let store span variant args =
          stmt span (Assign (slot, Aggregate (AggregatedAdt (tref, Some variant, None), args)))
        in
        let place = { kind = PlaceLocal LocalId.zero; ty = result.local_ty } in
        let field = { place with kind = PlaceProjection (slot, Field (Some some, FieldId.zero)) } in
        let case v : constant_expr = { kind = CDiscriminant (tref, v); ty = TScalar (TInteger (Signed Isize)) } in
        let data = {scrutinee = SwitchDiscriminant slot;
                    branches = [case some, BranchId.zero; case none, BranchId.of_int 1]; fallback = None} in
        let rewrite = object (self)
          inherit [_] map_statement_base
          method! visit_block () b =
            let update (s : statement) =
              let st = self#visit_statement () s in
              match s.kind with
              | Assign ({kind = PlaceLocal id; _}, _)
              | Call (_, {kind = PlaceLocal id; _}, _) when id = LocalId.zero ->
                  [st; store st.span some [Move place]]
              | Return ->
                  (* The original function has no uninitialized path to
                     Return. Fail if the lowered control flow violates
                     that invariant, never fabricate a return value. *)
                  let arm statements = {span = st.span; block_id = BlockId.zero; statements} in
                  let read = stmt st.span (Assign (place, Use (Move field, NoRetag))) in
                  [stmt st.span (Switch (data, [arm [read;st];arm [stmt st.span UndefinedBehavior]]))]
              | _ -> [st]
            in
            { b with statements = List.concat_map update b.statements }
        end in
        let b = rewrite#visit_block () block in
        { b with statements = store b.span none [] :: b.statements }
  in
  let visitor =
    object (self)
      inherit [_] map_statement_base
      method! visit_block () b =
        let rec update = function
          | [] -> []
          | (original : statement) :: rest ->
              let mixed =
                match original.kind with
                | Loop source when not (is_forward_label source) ->
                    (match result.local_ty with
                     | TScalar _ -> mixed_result_exits source
                     | _ -> false)
                | _ -> false
              in
              let st = self#visit_statement () original in
              match st.kind with
              | Loop loop when not (is_forward_label loop) ->
                  let loop, rest = sink_tail loop rest in
                  split_exit ~mixed st loop @ update rest
              | _ -> st :: update rest
        in
        { b with statements = update b.statements }
    end
  in
  let block = pack (visitor#visit_block () body.body) in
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
