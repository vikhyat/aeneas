module
public import Aeneas.RustTraverse
@[expose] public section
namespace Aeneas.TraverseTests
open Aeneas.Std Result alloc.vec

def bounded (limit : Nat) (v : Vec Nat) : Prop := ∀ x ∈ v.val, x ≤ limit

def fill (limit : Nat) (i : Usize) (v : Vec Nat) : Result (Vec Nat) := do
  if 0#usize < i then
    let j ← i - 1#usize
    let w ← v.push limit
    fill limit j w
  else ok v
partial_fixpoint

theorem fill_preserves (limit : Nat) (i : Usize) (v w : Vec Nat)
    (safe : bounded limit v) (run : fill limit i v = ok w) : bounded limit w := by
  rust_traverse i v w using fill.fixpoint_induct limit with [bounded]

def scan (s : Slice U8) (i : Usize) : Result Usize := do
  if i.val < s.length then
    let _ ← s.index_usize i
    let j ← i + 1#usize
    scan s j
  else ok i
partial_fixpoint

theorem scan_done (s : Slice U8) (i j : Usize) (start : i.val ≤ s.length)
    (run : scan s i = ok j) : j.val = s.length := by
  rust_traverse i j using scan.fixpoint_induct s with []

example (s : Slice U8) (i j : Usize) (_run : scan s i = ok j) : True := by
  fail_if_success
    have bad : j.val = s.length := by
      rust_traverse i j using scan.fixpoint_induct s with []
  trivial

#print axioms fill_preserves
#print axioms scan_done
end Aeneas.TraverseTests

namespace Aeneas.TraverseTests
open Aeneas.Std Result

def walk (f : Nat → Result (Bool × Nat)) (xs : List Bool) (s : Nat) : Result Nat := do
  match xs with
  | [] => ok s
  | enabled :: tail =>
    if enabled then
      let (stop, t) ← f s
      if stop then ok t else walk f tail t
    else walk f tail s
partial_fixpoint

theorem walk_keeps (f : Nat → Result (Bool × Nat)) (P : Nat → Prop)
    (preserves : ∀ s b t, f s = ok (b, t) → P s → P t)
    (xs : List Bool) (s t : Nat) (safe : P s) (run : walk f xs s = ok t) : P t := by
  rust_traverse xs s t using walk.fixpoint_induct f with [] via preserves

-- A contract for only one branch cannot discharge the other result.
example (f : Nat → Result (Bool × Nat)) (P : Nat → Prop)
    (_partialRule : ∀ s t, f s = ok (true, t) → P s → P t) : True := by
  fail_if_success
    have bad (xs : List Bool) (s t : Nat) (safe : P s) (run : walk f xs s = ok t) : P t := by
      rust_traverse xs s t using walk.fixpoint_induct f with [] via _partialRule
  trivial

#print axioms walk_keeps
end Aeneas.TraverseTests
