module
public import Aeneas.Rust
@[expose] public section

section
open Aeneas Aeneas.Std Result
namespace Demo
structure Counter where
  n : Nat
  tag : Bool

example (p : Counter → Prop)
    (run : ∃ s : Counter, p s ∧ (s.n = 0 ∨ s.tag = false)) :
    ∃ s, p s ∧ { s with n := 1 }.tag = s.tag := by
  rust_frame

def preserves (left right : Counter) : Prop :=
  left.tag = right.tag ∧ right.n = left.n + 1

example (s t : Counter) (x : Slice U32) (out : Slice U32) (n : Nat)
    (run : ∃ dst, core.slice.Slice.copy_from_slice core.marker.CopyU32 x x = ok dst ∧
      ({ s with n := s.n + 1 }, dst, s.n) = (t, out, n)) :
    preserves s t ∧ out = x ∧ n = s.n := by
  grind [preserves, → RustFrame.copied]
end Demo
end

section
open Aeneas Aeneas.Std Result
namespace InvertTest

def project {A E : Type} (p : Result (core.result.Result (A × A) E)) : Result (core.result.Result A E) := do
  let r ← p
  match r with
  | .Ok pair => ok (.Ok pair.1)
  | .Err e => ok (.Err e)

example {A E : Type} (p : Result (core.result.Result (A × A) E)) (x : A)
    (h : project p = ok (.Ok x)) :
    ∃ y, p = ok (.Ok (x, y)) := by
  rust_invert h [project]

-- Returning a Rust error still counts as a normal Aeneas return.
example {A E : Type} (p : Result (core.result.Result (A × A) E)) (e : E)
    (h : project p = ok (.Err e)) :
    p = ok (.Err e) := by
  rust_invert h [project]

def replaceIf {A E : Type} (valid : Bool) (err : E) (op : Result (A × A)) :
    Result (core.result.Result A E) := do
  if valid then
    let (_, y) ← op
    ok (.Ok y)
  else ok (.Err err)

example {A E : Type} (valid : Bool) (err : E) (op : Result (A × A)) (y : A)
    (h : replaceIf valid err op = ok (.Ok y)) :
    valid = true ∧ ∃ x, op = ok (x, y) := by
  rust_invert h [replaceIf]

end InvertTest
end

section
open Aeneas Aeneas.Std Aeneas.Std.WP

example (a : Slice U32) (i j : Usize) (x : U32) (hi : i.val < a.length)
    (hj : j.val < a.length) (ne : i.val ≠ j.val) :
    a.update i x ⦃ b => b.length = a.length ∧ b.val[j.val]! = a.val[j.val]! ⦄ := by
  rust_update []

example (a : alloc.vec.Vec U32) (i : Usize) (hi : i.val < a.length) (x : U32) :
    (a.set i x).val[i.val]! = x := by
  rust_update []

example (n i j : Nat) (x : BitVec n) (hi : i < n) :
    (x ||| ((1#n) <<< i)).getLsbD j = true ↔ x.getLsbD j = true ∨ i = j := by
  rust_update []

example (n i j : Nat) (hi : n ≤ i) :
    ((1#n) <<< i).getLsbD j = false := by
  rust_update []

example (a : Slice U32) (i : Usize) (hi : i.val < a.length) :
    i.val + 1 ≤ Usize.max := by
  rust_bounds
end

section
open Aeneas Aeneas.Std

namespace Aeneas.LoopExamples
def drain (xs : List Nat) (init : Nat) : Result Nat :=
  match xs with
  | [] => .ok init
  | _ :: tail => drain tail (init + 1)
partial_fixpoint

example : ∀ xs init n, drain xs init = .ok n → n = init + xs.length := by
  rust_loop using drain.fixpoint_induct
  intro f ih xs init n ran
  cases xs with
  | nil => simpa using ran.symm
  | cons a xs =>
    specialize ih xs (init + 1) n ran
    simp [ih, Nat.add_comm 1, Nat.add_assoc]

end Aeneas.LoopExamples
end

#print axioms Aeneas.admissible_of_success
#print axioms Aeneas.RustFrame.copied
#print axioms Aeneas.RustInvert.bind_ok_iff
#print axioms Aeneas.getLsbD_one_shl
