module
public import Aeneas.RustGrind
@[expose] public section
namespace Aeneas.RustBranches
open Aeneas.Std Result Aeneas.Std.WP

/-- Check a branching computation separately, then prove its continuation once
with the exact return equation available for later reasoning. -/
theorem join_bind {α β : Type} {m : Result α} {f : α → Result β} {P : β → Prop}
    (safe : m ⦃ _ => True ⦄)
    (next : ∀ a, m = ok a → f a ⦃ P ⦄) :
    (m >>= f) ⦃ P ⦄ := by
  obtain ⟨a, eq, _⟩ := step_witness safe
  rw [eq]
  simpa using next a eq

macro "rust_join" : tactic =>
  `(tactic| (
    apply join_bind
    case' safe => split
    case' next =>
      intro x h
      try rust_expose h []))

macro "rust_branches" " [" es:term,* "]" : tactic =>
  `(tactic| (
    try simp only [bind_ok, $[$es:term],*]
    repeat' first | assumption | rfl | step | rust_join | simp | split
    all_goals grind only [= Result.ok.injEq]))

end Aeneas.RustBranches
