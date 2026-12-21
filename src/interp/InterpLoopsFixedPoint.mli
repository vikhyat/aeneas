open Values
open Cps
open Contexts
open InterpUtils

(** Only evaluations that can feed synthesis need a continuation. *)
type loop_body = {
  evaluate : stl_cm_fun;
  results : eval_ctx -> (eval_ctx * statement_eval_res) list;
}

(** Compute a fixed-point for the context at the entry of the loop. We also
    return:
    - the sets of fixed ids
    - the map from region group id to the corresponding abstraction appearing in
      the fixed point (this is useful to compute the return type of the loop
      backward functions for instance). Note that this is a partial map: the
      loop doesn't necessarily introduce an abstraction for each input region of
      the function.

    Rem.: the list of symbolic values should be computable by simply exploring
    the fixed point environment and listing all the symbolic values we find. In
    the future, we might want to do something more precise, by listing only the
    values which are read or modified (some symbolic values may be ignored). *)
val compute_loop_entry_fixed_point :
  config ->
  Meta.span ->
  loop_id ->
  loop_body ->
  eval_ctx ->
  eval_ctx * ids_sets

type loop_body_checkpoint =
  (eval_ctx * statement_eval_res) list
  * (SymbolicAst.expr list -> SymbolicAst.expr)

type break_ctx =
  | NoBreak  (** The loop doesn't contain any break *)
  | Single of loop_body_checkpoint option
      (** No join. Keep the evaluated body for synthesis only if analysis
          started from the unchanged fixed point. *)
  | Multiple of (eval_ctx * abs list)  (** We joined multiple break contexts *)

val compute_loop_break_context :
  config ->
  Meta.span ->
  LoopId.id ->
  loop_body ->
  eval_ctx ->
  AbsId.Set.t ->
  DummyVarId.Set.t ->
  break_ctx
