module
public import Aeneas.RustBranches
@[expose] public section
namespace Aeneas.RustBranchesTests
open Aeneas.Std Result Aeneas.Std.WP

def select (b : Bool) (x y : Nat) : Result Nat := do
  let z ← if b then ok x else ok y
  ok (z + 1)

theorem test_select (b : Bool) (x y : Nat) : select b x y ⦃ z => z = x + 1 ∨ z = y + 1 ⦄ := by
  rust_branches [select]

example (b : Bool) (s : Slice U8) (i j : Usize) (hi : i.val < s.length)
    (hj : j.val < s.length) :
    (do let v ← if b then s.index_usize i else s.index_usize j
        ok (v, v)) ⦃ r => r.1 = r.2 ⦄ := by
  rust_branches []

example (_b : Bool) : True := by
  fail_if_success
    have : (if _b then ok 0 else fail .arrayOutOfBounds : Result Nat) ⦃ _ => True ⦄ := by
      rust_branches []
  trivial

end Aeneas.RustBranchesTests
namespace Aeneas.RustBranchesTests
open Aeneas.Std Result Aeneas.Std.WP

example (b : Bool) (x y : Nat) : select b x y ⦃ z => z = x + 1 ∨ z = y + 1 ⦄ := by
  unfold select
  rust_join
  all_goals rust_branches []

def sum (b c d e f g h i : Bool) : Result Nat := do
  let p ← if b then ok 1 else ok 0
  let q ← if c then ok 1 else ok 0
  let r ← if d then ok 1 else ok 0
  let s ← if e then ok 1 else ok 0
  let t ← if f then ok 1 else ok 0
  let u ← if g then ok 1 else ok 0
  let v ← if h then ok 1 else ok 0
  let w ← if i then ok 1 else ok 0
  ok (p+q+r+s+t+u+v+w)

theorem bound (b c d e f g h i : Bool) : sum b c d e f g h i ⦃ x => x ≤ 8 ⦄ := by
  rust_branches [sum]
#print axioms bound

end Aeneas.RustBranchesTests
