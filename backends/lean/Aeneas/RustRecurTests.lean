module
public import Aeneas.RustRecur
@[expose] public section
namespace Aeneas.RecurTests
open Aeneas.Std Result

def walk (cap i : Usize) : Result Usize := do
  if i.val < cap.val then
    let j ← i + 1#usize
    walk cap j
  else ok i
partial_fixpoint

def Valid (cap i : Usize) : Prop := i.val ≤ cap.val

theorem walk_end (cap i n : Usize) (bounded : Valid cap i)
    (run : walk cap i = ok n) : n.val = cap.val := by
  rw [walk] at run
  split at run
  · obtain ⟨next, inc, rest⟩ := RustInvert.bind_ret_iff.mp run
    rust_recur walk_end at rest [Valid]
  · unfold Valid at bounded
    grind
termination_by cap.val - i.val
decreasing_by rust_decrease []

#print axioms walk_end
end Aeneas.RecurTests

namespace Aeneas.RecurTests
open Aeneas.Std Result
example (cap i n : Usize) (bounded : Valid cap i)
    (run : walk cap i = ok n) : n.val = cap.val := by
  fail_if_success (clear bounded; rust_recur walk_end at run [Valid])
  rust_recur walk_end at run [Valid]

example (i j k : Usize) (inc : i + 1#usize = ok j) (dec : k - 1#usize = ok i) :
    k.val = j.val := by
  fail_if_success (clear inc; rust_decrease [])
  rust_decrease []
end Aeneas.RecurTests
