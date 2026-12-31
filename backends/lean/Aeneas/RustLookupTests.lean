module
public import Aeneas.RustLookup
@[expose] public section
namespace Aeneas.RustLookup.Tests
open Aeneas.Std alloc.vec Result

def read (s : Slice U32) (v : Vec U8) (i : Usize) : Result U8 := do
  let j ← s.index_usize i
  v.index_usize (UScalar.cast .Usize j)

variable (s : Slice U32) (v : Vec U8) (i : Usize) (x : U8)

theorem exactRead (r : read s v i = ok x) (j : U32) (h : s.val[i.val]? = some j) :
    i.val < s.length ∧ j.val < v.length ∧ v.val[j.val]? = some x := by
  fail_if_success (clear h; rust_lookup r [read])
  rust_lookup r [read]

example (r : read s v i = ok x) (p : U8 → Prop)
    (inv : ∀ k (h : k < v.val.length), p v.val[k]) : p x := by
  rust_lookup r [read]

example (r : read s v i = ok x) (p : U8 → Prop)
    (inv : ∀ a ∈ v.val, p a) : p x := by
  rust_lookup r [read]

example (r : read s v i = ok x) (p : U8 → Prop)
    (inv : ∀ (k : Nat) a, v.val[k]? = some a → p a) : p x := by
  rust_lookup r [read]

example (r : read s v i = ok x) :
    ∃ j : U32, s.val[i.val]? = some j ∧ v.val[j.val]? = some x := by
  rust_lookup r [read]

def linked (a : Vec U16) (b : Slice U8) (c : Vec U32) (k : Usize) : Result U32 := do
  let i ← a.index_usize k
  let j ← b.index_usize (UScalar.cast .Usize i)
  c.index_usize (UScalar.cast .Usize j)

def Aligned (a : Vec U16) (b : Slice U8) (c : Vec U32) : Prop :=
  ∀ (k : Nat) i j y, a.val[k]? = some i → b.val[i.val]? = some j →
    c.val[j.val]? = some y → y.val = k

example (a : Vec U16) (b : Slice U8) (c : Vec U32) (k : Usize) (y : U32)
    (inv : Aligned a b c) (r : linked a b c k = ok y) : y.val = k.val := by
  fail_if_success (clear inv; rust_lookup r [linked])
  rust_lookup r [linked, Aligned]

example (r : read s v i = ok x) (p : U8 → Prop)
    (inv : ∀ k (h : k < v.length), p v[k]) : p x := by
  rust_lookup r [read]

example (j : U64) (r : v.index_usize (UScalar.cast .Usize j) = ok x)
    (fits : j.val < 2 ^ UScalarTy.Usize.numBits) : v.val[j.val]? = some x := by
  fail_if_success (clear fits; rust_lookup r [])
  rust_lookup r []

example (r : read s v i = ok x) :
    ∃ hi : i.val < s.length, ∃ hj : s.val[i.val].val < v.length,
      v.val[s.val[i.val].val] = x := by
  rust_lookup r [read]

#print axioms exactRead
end Aeneas.RustLookup.Tests
