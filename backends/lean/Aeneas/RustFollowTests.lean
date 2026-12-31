module
public import Aeneas.RustFollow
public import Aeneas.RustChain
@[expose] public section
namespace Aeneas.RustFollowTests
open Aeneas.Std Result WP alloc.vec

example (ids : Slice U32) (items : Vec Nat) (i : Usize) (start : i.val < ids.length)
    (bounds : ∀ k, k < ids.length → ids.val[k]!.val < items.length) :
    (do let j ← ids.index_usize i
        let v ← items.index_usize (UScalar.cast .Usize j)
        ok (v + 1)) ⦃ r => r = items.val[ids.val[i.val]!.val]! + 1 ⦄ := by
  fail_if_success (clear start; rust_follow)
  rust_follow
  fail_if_success (clear bounds; rust_follow)
  rust_follow
  simp

#print axioms Aeneas.RustFollow.slice
#print axioms Aeneas.RustFollow.vec
end Aeneas.RustFollowTests

namespace Aeneas.RustFollowTests
open Aeneas.Std Result WP alloc.vec

example (s : Slice (U32 × Nat)) (i : Usize) (v : Vec Nat)
    (key : U32) (n x : Nat) (known : s.val[i.val]? = some (key,n))
    (actual : v.val[key.val]? = some x) :
    (do let a ← s.index_usize i
        let y ← Aeneas.Std.uncurry (fun k _ => v.index_usize (UScalar.cast .Usize k)) a
        ok (y + a.2)) ⦃ r => r = x + n ⦄ := by
  rust_follow using known []
  rust_follow using actual []
  simp

example (s : Slice Nat) (i j : Usize) (x : Nat) (known : s.val[j.val]? = some x)
    (eq : i.val = j.val) :
    (do let a ← s.index_usize i; ok (a + 1)) ⦃ r => r = x + 1 ⦄ := by
  fail_if_success rust_follow using known []
  rust_follow using known [eq]
  simp

#print axioms Aeneas.RustFollow.knownSlice
#print axioms Aeneas.RustFollow.knownVec
end Aeneas.RustFollowTests
