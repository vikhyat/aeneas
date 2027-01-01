module
public import Lean
@[expose] public section

namespace Aeneas.RustState

universe u v
variable {S E A B : Type u} {V : Sort v} {view : S → V}

/-- A successful computation leaves the observed portion of the state unchanged.
The state may change elsewhere. No statement about failing runs is implied. -/
def Preserves (view : S → V) (action : StateT S (Except E) A) : Prop :=
  ∀ s a t, action.run s = .ok (a,t) → view t = view s

theorem pureRule (x : A) : Preserves (E := E) view (pure x) := by
  intro s a t h
  change Except.ok (ε := E) (x,s) = .ok (a,t) at h
  cases h
  rfl

theorem bindRule {x : StateT S (Except E) A} {k : A → StateT S (Except E) B}
    (first : Preserves view x) (rest : ∀ a, Preserves view (k a)) :
    Preserves view (x >>= k) := by
  intro s b t run
  change (x.run s >>= fun z => (k z.1).run z.2) = Except.ok (b,t) at run
  cases h : x.run s with
  | error e => rw [h] at run; cases run
  | ok z =>
    rw [h] at run
    exact (rest z.1 z.2 b t run).trans (first s _ _ h)

theorem mapMRule {f : A → StateT S (Except E) B} {xs : List A}
    (step : ∀ a, Preserves view (f a)) : Preserves view (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact pureRule _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact bindRule (step x) fun _ => bindRule ih fun _ => pureRule _

open Lean Elab Tactic in
/-- Decompose a stateful action using contracts for opaque calls. Supply the
observation explicitly so user-defined preservation predicates also work. -/
elab "rust_state " obs:term " unfolding " "[" defs:term,* "]" " via " "[" cs:term,* "]" : tactic => focus do
  evalTactic (← `(tactic| (
    try dsimp only [$[$defs:term],*]
    change Preserves $obs:term _)))
  let mut rule ← `(tactic| (first
    | assumption
    | with_reducible apply mapMRule
    -- Reduce concrete actions before splitting a bind. A write based on a
    -- previous read may preserve the observation only for that read's value.
    | (solve | intro s a t run; cases run <;> rfl)
    | with_reducible apply bindRule
    | split))
  for c in cs.getElems.reverse do
    rule ← `(tactic| (first | apply $c:term | $rule:tactic))
  for _ in [:128] do
    let g :: _ ← getGoals | return
    if (← g.getType).isForall then
      evalTactic (← `(tactic| intro))
    else
      evalTactic rule
  unless (← getGoals).isEmpty do
    throwError "state traversal exceeded 128 steps"

end Aeneas.RustState
