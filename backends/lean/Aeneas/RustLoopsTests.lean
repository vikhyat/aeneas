module
public import Aeneas.RustLoops
@[expose] public section
namespace Aeneas.LoopTests
open Aeneas.Std Result

def drain (xs : List Nat) (acc : Nat) : Result Nat :=
  match xs with
  | [] => ok acc
  | _ :: tail => drain tail (acc + 1)
partial_fixpoint

example : ∀ xs init n, drain xs init = ok n → n = init + xs.length := by
  rust_invariant using drain.fixpoint_induct

def walk (cap i : Nat) : Result Nat :=
  if i < cap then walk cap (i+1) else ok i
partial_fixpoint

example (cap : Nat) : ∀ i n, i ≤ cap → walk cap i = ok n → n = cap := by
  rust_invariant using walk.fixpoint_induct cap

def walkChecked (cap i : Usize) : Result Usize := do
  if i < cap then
    let j ← i + 1#usize
    walkChecked cap j
  else ok i
partial_fixpoint

example (cap : Usize) : ∀ i n, i.val ≤ cap.val → walkChecked cap i = ok n → n.val = cap.val := by
  rust_invariant using walkChecked.fixpoint_induct cap

def transfer (i acc : Usize) : Result Usize := do
  if 0#usize < i then
    let j ← i - 1#usize
    let next ← acc + 1#usize
    transfer j next
  else ok acc
partial_fixpoint

def conservation (i acc n : Usize) : Prop := n.val = i.val + acc.val

theorem transfer_ok : ∀ i acc n, transfer i acc = ok n → conservation i acc n := by
  rust_loop using transfer.fixpoint_induct
  rust_loop_step [conservation]

#print axioms transfer_ok

def scan (s : Slice U8) (i : Usize) : Result Usize := do
  if i.val < s.length then
    let _ ← s.index_usize i
    let j ← i + 1#usize
    scan s j
  else ok i
partial_fixpoint

example (s : Slice U8) : ∀ i n, i.val ≤ s.length → scan s i = ok n → n.val = s.length := by
  rust_invariant using scan.fixpoint_induct s

-- Without the initial bound, the loop may exit above the cap.
example (_cap : Nat) : True := by
  fail_if_success
    have bad : ∀ i n, walk _cap i = ok n → n = _cap := by
      rust_invariant using walk.fixpoint_induct _cap
  trivial

-- The increment changes the accumulator even though the sum is conserved.
example : True := by
  fail_if_success
    have bad : ∀ i acc n, transfer i acc = ok n → n.val = acc.val := by
      rust_invariant using transfer.fixpoint_induct
  trivial

end Aeneas.LoopTests

namespace Aeneas.LoopTests
open Aeneas.Std

-- The same step rule proves termination when the caller supplies the
-- contract for successful increments on the active interval.
def advance (limit : Usize) (inc : Usize → Usize)
    (ok : ∀ i : Usize, i.val < limit.val → i + 1#usize = Result.ok (inc i))
    (i : Usize) : Usize :=
  if _h : i.val < limit.val then advance limit inc ok (inc i) else i
termination_by limit.val - i.val
decreasing_by rust_loop_step []

end Aeneas.LoopTests
