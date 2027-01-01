module
public import Aeneas.RustLoops
public import Aeneas.RustCollections
@[expose] public section
namespace Aeneas
open Aeneas.Std Result RustInvert RustInvariant

/-- Fold successful recursive calls into the induction hypothesis. Keep collection
updates relational so the membership facts are available before recursion. -/
macro "rust_traverse_step" " [" defs:term,* "]" : tactic =>
  `(tactic| (
    intros
    try simp only [bind_ok_iff, bind_ret_iff, Prod.exists, lift, bind_ok,
      ok.injEq, ite_eq_iff, Aeneas.Std.uncurry, $[$defs:term],*] at *
    open scoped RustLoops RustCollections RustOwnership in
      grind [→ mem_set, → vec_push, → List.mem_of_getElem?]))

/-- Generalize the loop inputs and result before fixpoint induction. Leave fixed
arguments in context and apply them to the rule. List predicates to unfold in
brackets. This proves properties conditional on a successful return. -/
macro "rust_traverse " xs:ident+ " using " rule:term " with " "[" defs:term,* "]" : tactic =>
  `(tactic| (
    revert $xs:ident*
    rust_loop using $rule
    rust_traverse_step [$defs,*]))

/-- Split branches only in the final premise, which must be the execution equation. Use the supplied callback
contract as a forward rule for successful intermediate calls. -/
macro "rust_traverse_step" " [" defs:term,* "]" " via " cb:term : tactic =>
  `(tactic| (
    have callback := $cb:term
    try simp only [$[$defs:term],*]
    intros
    rename_i run
    try dsimp only at *
    repeat' split at run
    all_goals rust_traverse_step [$defs,*]))

macro "rust_traverse " xs:ident+ " using " rule:term " with " "[" defs:term,* "]"
    " via " cb:term : tactic =>
  `(tactic| (
    revert $xs:ident*
    rust_loop using $rule
    rust_traverse_step [$defs,*] via $cb:term))

open Lean Meta Elab Tactic

/-- Recover the fixed arguments from the conclusion of Lean's generated
induction rule. They need not form a prefix of the original function. -/
private meta def traversalArgs (call : Expr) : TacticM (Expr × Array FVarId) := do
  let some fnName := call.getAppFn.constName? | throwError "expected a named loop"
  let ruleName ← realizeGlobalConstNoOverloadWithInfo (mkIdent (fnName ++ `fixpoint_induct))
  let rule ← mkConstWithFreshMVarLevels ruleName
  forallTelescope (← inferType rule) fun params conclusion => do
    let mut fixed := #[]
    let mut varying := #[]
    unless params.size ≥ 3 && conclusion.isApp do
      throwError "expected a fixpoint induction rule"
    let pattern ← lambdaTelescope conclusion.appArg! fun _ body => pure body.getAppArgs
    let args := call.getAppArgs
    for x in params.take (params.size - 3) do
      let some i := pattern.idxOf? x | throwError "unsupported fixed argument"
      let some arg := args[i]? | throwError "incomplete recursive call"
      fixed := fixed.push arg
    for x in args do
      unless fixed.contains x do
        unless x.isFVar do throwError "generalize computed loop inputs first"
        varying := varying.push x.fvarId!
    return (mkAppN rule fixed, varying)

-- Traverse only value fields. The implicit type parameters of a polymorphic
-- tuple must remain fixed throughout the induction.
private meta partial def returnVars (value : Expr) : MetaM (Array FVarId) := do
  if value.isFVar then return #[value.fvarId!]
  if value.isAppOfArity ``Prod.mk 4 then
    return (← returnVars value.appFn!.appArg!) ++ (← returnVars value.appArg!)
  throwError "generalize the return value first"

/-- Infer the induction rule and its varying inputs from a successful run.
The result should be a variable or a tuple of variables. -/
syntax "rust_traverse" " at " ident " with " "[" term,* "]" (" via " term)? : tactic
elab_rules : tactic
| `(tactic| rust_traverse at $run:ident with [$defs,*] $[via $cb:term]?) =>
    withMainContext do
  let some (_, call, result) := (← (← getFVarId run).getType).eq?
    | throwErrorAt run "expected a successful execution equation"
  unless result.isAppOf ``Result.ok do throwErrorAt run "expected a successful return"
  let (rule, inputs) ← traversalArgs call
  let principle ← Term.exprToSyntax rule
  let outputs ← returnVars result.appArg!
  liftMetaTactic fun goal => do
    let (_, g) ← goal.revert (inputs ++ outputs) (preserveOrder := true)
    return [g]
  evalTactic (← `(tactic| rust_loop using $principle))
  if let some contract := cb then
    evalTactic (← `(tactic| rust_traverse_step [$defs,*] via $contract))
  else
    evalTactic (← `(tactic| rust_traverse_step [$defs,*]))

end Aeneas
