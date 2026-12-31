module
public import Aeneas.RustCollections
@[expose] public section
namespace Aeneas.RustChain
open Aeneas.Std Result WP alloc.vec

theorem lookup {α : Type u} {xs : List α} {i : Nat} {h : i < xs.length} :
    xs[i] ∈ xs ∧ xs[i]? = some xs[i] := by
  exact ⟨List.getElem_mem h, List.getElem?_eq_getElem h⟩

scoped grind_pattern lookup => xs[i]'h

/-- Step through checked reads, using earlier elements to instantiate quantified
bounds. Supply local definitions of the computation and its invariants in brackets. -/
macro "rust_chain" " [" es:term,* "]" : tactic =>
  `(tactic| (
    try simp only [$[$es:term],*] at *
    repeat' step
    all_goals open scoped Aeneas.RustChain in grind [= UScalar.cast_val_eq, ← Nat.mod_le]))

end Aeneas.RustChain
