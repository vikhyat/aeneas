module
public import Aeneas.RustForward
@[expose] public section

namespace Aeneas
open Lean Meta Elab Tactic

-- Inspect just one layer of fields. Recursing into arbitrary environments
-- could add unrelated equations to each branch.
private meta def contracts (value : Expr) : MetaM (Array Expr) := do
  let type ← inferType value
  let mut facts := #[]
  if ← isProp type then facts := facts.push value
  let some key := type.getAppFn.constName? | return facts
  if isStructure (← getEnv) key then
    for fld in getStructureFields (← getEnv) key do
      let projected ← mkProjection value fld
      if ← isProp (← inferType projected) then facts := facts.push projected
  return facts

/-- Propagate a local bundle of callback contracts through a successful run.
Only proof fields are projected. Ordinary proof terms and specialized
theorems can be mixed with records. With an empty list, look for local
proof records whose fields mention successful returns. -/
elab "rust_callbacks " run:ident " [" defs:term,* "]" " via " "[" cs:term,* "]" : tactic =>
    withMainContext do
  let mut rules := #[]
  if cs.getElems.isEmpty then
    for localDecl in ← getLCtx do
      if localDecl.isImplementationDetail then continue
      unless ← isProp localDecl.type do continue
      for candidate in ← contracts localDecl.toExpr do
        if candidate.isFVar then continue
        let ty ← inferType candidate
        if (ty.find? (fun e => e.isAppOf ``Aeneas.Std.Result.ok)).isSome then
          rules := rules.push candidate
  for c in cs.getElems do
    let value ← instantiateMVars (← elabTermForApply c false)
    if value.hasMVar then throwErrorAt c "specialize the contract arguments first"
    let facts ← contracts value
    if facts.isEmpty then throwErrorAt c "expected a proof or a record with proof fields"
    rules := rules ++ facts
  let mut goal ← getMainGoal
  for fact in rules do
    if !fact.isFVar then
      let (_, next) ← goal.note (← mkFreshUserName `contract) fact
      goal := next
  replaceMainGoal [goal]
  evalTactic (← `(tactic| rust_forward $run:ident [$defs,*] via []))

end Aeneas
