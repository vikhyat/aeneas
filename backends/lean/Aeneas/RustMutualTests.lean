module
public import Aeneas.RustMutual
@[expose] public section
open Aeneas Aeneas.Std Result
namespace Aeneas.MutualTests

mutual
def row (x n : Nat) : Result Nat :=
  match n with
  | 0 => ok x
  | k+1 => col k x 0
partial_fixpoint
def col (n y k : Nat) : Result Nat :=
  if n = 0 then ok (y+k) else row (y+k) n
partial_fixpoint
end

def returns (P : Nat → Prop) (r : Result Nat) := ∀ z, r = ok z → P z

theorem good (a b : Nat) : ∀ c, row a b = ok c → a ≤ c := by
  rust_mutual using row.fixpoint_induct with
    [(fun f => ∀ x n, returns (x ≤ ·) (f x n)),
     (fun f => ∀ n y k, returns (y ≤ ·) (f n y k))] at [a, b]
  · intro f ih x n z run
    cases n with
    | zero => simp at run; omega
    | succ k => exact ih k x 0 z run
  · intro f ih n y k z run
    dsimp only at run
    split at run
    · simp at run; omega
    · exact Nat.le_trans (Nat.le_add_right y k) (ih _ _ z run)

-- Termination requires a separate argument, even if the other invariant
-- only constrains successful results.
example (a b : Nat) (run : ∃ z, row a b = ok z) : ∃ z, row a b = ok z := by
  fail_if_success
    rust_mutual using row.fixpoint_induct with
      [(fun f => ∀ x n, ∃ z, f x n = ok z),
       (fun f => ∀ n y k, returns (y ≤ ·) (f n y k))] at [a, b]
  exact run

example (a b : Nat) : ∀ c, row a b = ok c → a ≤ c := by
  fail_if_success
    rust_mutual using row.fixpoint_induct with
      [(fun f => ∀ x n, returns (x ≤ ·) (f x n)),
       (fun f => ∀ n y k, ∃ z, f n y k = ok z)] at [a, b]
  exact good a b

#print axioms good
end Aeneas.MutualTests

namespace Aeneas.MutualTests

mutual
def firstPass (x : Nat) : Result Nat := secondPass x
partial_fixpoint
def secondPass (x : Nat) : Result Nat := thirdPass x
partial_fixpoint
def thirdPass (x : Nat) : Result Nat :=
  if x = 0 then ok 0 else firstPass (x - 1)
partial_fixpoint
end

theorem secondReturnsZero (x : Nat) : ∀ z, secondPass x = ok z → z = 0 := by
  rust_mutual using secondPass.fixpoint_induct with
    [(fun f => ∀ n, returns (· = 0) (f n)),
     (fun f => ∀ n, returns (· = 0) (f n)),
     (fun f => ∀ n, returns (· = 0) (f n))] at [x]
  · intro _ ih; exact ih
  · intro _ ih; exact ih
  · intro f ih n z h
    dsimp only at h
    split at h
    · simpa using h.symm
    · exact ih _ _ h

#print axioms secondReturnsZero
end Aeneas.MutualTests
