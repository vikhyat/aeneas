module
public import Aeneas.RustChain
@[expose] public section
namespace Aeneas.RustChainTests
open Aeneas.Std Result WP alloc.vec

example (v : Slice Usize) (i : Usize) (h : i.val < v.length)
    (b : ∀ x ∈ v.val, x.val < v.length) :
    (do let j ← v.index_usize i; v.index_usize j) ⦃ _ => True ⦄ := by
  fail_if_success (clear b; rust_chain [])
  rust_chain []

example (v : Vec U32) (w : Slice Nat) (i : Usize) (h : i.val < v.length)
    (b : ∀ (k : Nat) (x : U32), v.val[k]? = some x → x.val < w.length) :
    (do let j ← v.index_usize i; w.index_usize (UScalar.cast .Usize j)) ⦃ x => x ∈ w.val ⦄ := by
  rust_chain []

def follow (indices : Slice Usize) (rows : Vec (Slice Nat)) (i : Usize) : Result Nat := do
  let j ← indices.index_usize i
  let row ← rows.index_usize j
  row.index_usize i

theorem follow_safe (indices : Slice Usize) (rows : Vec (Slice Nat)) (i : Usize)
    (start : i.val < indices.length)
    (next : ∀ j ∈ indices.val, j.val < rows.length)
    (last : ∀ (k : Nat) (j : Usize) (row : Slice Nat),
      indices.val[k]? = some j → rows.val[j.val]? = some row → k < row.length) :
    follow indices rows i ⦃ _ => True ⦄ := by
  fail_if_success (clear last; rust_chain [follow])
  rust_chain [follow]

#print axioms follow_safe

end Aeneas.RustChainTests
