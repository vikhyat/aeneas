module
public import Aeneas.RustSymbolic
@[expose] public section

namespace Aeneas
open Lean Meta Elab Tactic

/-- Collect the predicates at the boundaries of a contract, without descending
into arbitrary functions appearing inside an execution equation. -/
private meta def heads (e : Expr) : Array Name :=
  if e.isAppOfArity ``And 2 then
    (e.getAppArgs.map fun a => a.getAppFn.constName?).filterMap id
  else
    e.getAppFn.constName?.toList.toArray

-- A predicate on a whole state may coincide definitionally with a predicate
-- on some fields, or package it in a conjunction. Expose only definitions
-- linking two predicates named in the invariant or the supplied contracts.
private meta def bridges (names : List Name) : TacticM (Array Ident) := do
  let mut preds := #[]
  for n in names do
    let ci ← getConstInfo n
    let found ← forallTelescope ci.type fun xs ret => do
      let mut found := heads ret
      for x in xs do
        let t ← inferType x
        if ← isProp t then found := found ++ heads t
      return found
    preds := preds ++ found
  let mut result := #[]
  for p in preds.toList.eraseDups do
    let .defnInfo info ← getConstInfo p | continue
    let exposed ← lambdaTelescope info.value fun _ body =>
      pure ((heads body).any fun q => q != p && preds.contains q)
    if exposed then result := result.push (mkIdent p)
  return result

/-- Project the invariant on the incoming state and propagate forward contracts
through a successful computation, including state updates returned by callbacks. -/
elab "rust_project " h:ident " [" defs:term,* "]" " from " inv:ident " via " "[" rules:ident,* "]" : tactic =>
    withMainContext do
  let t ← (← getFVarId inv).getType
  let some predName := t.getAppFn.constName? | throwErrorAt inv "expected a named invariant"
  let .inductInfo invInfo ← getConstInfo predName
    | throwErrorAt inv "expected an inductive invariant"
  let names ← rules.getElems.mapM fun r => realizeGlobalConstNoOverloadWithInfo r
  let links ← bridges (invInfo.ctors ++ names.toList)
  let p := mkIdent predName
  evalTactic (← `(tactic| focus (
    rust_paths $h:ident [$defs,*]
    grind (gen := 12) [cases $p:ident, $[$links:ident],*, $[→ $rules:ident],*])))

end Aeneas
