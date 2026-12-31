module
public import Aeneas.RustGrind
@[expose] public section

namespace Aeneas.RustSpecs
open Aeneas.Std Result WP

theorem call_bind {α β : Type} {m : Result α} {k : α → Result β}
    {P : α → Prop} {Q : β → Prop} (spec : m ⦃ P ⦄)
    (next : ∀ x, m = ok x → P x → k x ⦃ Q ⦄) :
    (m >>= k) ⦃ Q ⦄ := by
  obtain ⟨x, eq, facts⟩ := step_witness spec
  simpa only [eq, Bind.bind, bind_ok] using next x eq facts

theorem call_run {α β : Type} {m : Result α} {k : α → Result β}
    {P : α → Prop} {b : β} (h : (m >>= k) = ok b)
    (spec : m ⦃ P ⦄)
    {Q : Prop} (next : ∀ x, m = ok x → P x → k x = ok b → Q) : Q := by
  obtain ⟨x, eq, facts⟩ := step_witness spec
  exact next x eq facts (by simpa only [eq, Bind.bind, bind_ok] using h)

theorem call_partial {α β : Type} {m : Result α} {k : α → Result β}
    {P : α → Prop} {b : β} (h : (m >>= k) = ok b)
    (spec : ∀ x, m = ok x → P x)
    {Q : Prop} (next : ∀ x, m = ok x → P x → k x = ok b → Q) : Q := by
  obtain ⟨x, eq, rest⟩ := RustInvert.bind_ret_iff.mp h
  exact next x eq (spec x eq) rest

/-- Consume the first bind of a WP goal using a checked specification.
Infer arguments from the call and discharge premises by assumption or arithmetic.
Keep the result, its execution equation and its postcondition in scope. -/
macro "rust_call " s:term " as " "⟨" x:ident "," eq:ident "," facts:ident "⟩" : tactic =>
  `(tactic| (
    apply call_bind
    · apply $s <;> first | assumption | omega
    intro $x:ident $eq:ident $facts:ident))

/-- Advance an observed successful run, rebinding the hypothesis to the rest
of the computation. Here a partial specification also suffices. -/
macro "rust_call " s:term " at " h:ident " as " "⟨" x:ident "," eq:ident "," facts:ident "⟩" : tactic =>
  `(tactic| (
    first
    | (apply call_run $h; focus apply $s <;> first | assumption | omega)
    | (apply call_partial $h; focus apply $s <;> first | assumption | omega)
    intro $x:ident $eq:ident $facts:ident $h:ident))

end Aeneas.RustSpecs
