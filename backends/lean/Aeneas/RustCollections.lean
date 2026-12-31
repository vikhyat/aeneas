module
public import Aeneas.RustGrind

@[expose] public section
namespace Aeneas.RustInvariant
open Aeneas.Std alloc.vec Result

variable {α : Type u} {x y : α} {xs : List α} {i : Nat}

/-- An update can only introduce the written element, even for an unchecked index. -/
theorem mem_set (h : y ∈ xs.set i x) : y = x ∨ y ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i <;> simp at h ⊢ <;> grind

/-- Invert a successful push without requiring a separate capacity bound. -/
theorem vec_push {v dst : Vec α} (h : v.push x = ok dst) :
    dst.val = v.val ++ [x] := by
  simp only [Vec.push] at h
  split at h <;> simp at h
  subst dst
  simp

/-- Preserve membership and indexed invariants through collection updates and
appends. Supply definitions of local invariants in brackets. -/
macro "rust_preserve" " [" es:term,* "]" : tactic =>
  `(tactic| (
    try simp only [$[$es:term],*] at *
    open scoped Aeneas.RustCollections in
      grind [→ mem_set, → vec_push]))

end Aeneas.RustInvariant
