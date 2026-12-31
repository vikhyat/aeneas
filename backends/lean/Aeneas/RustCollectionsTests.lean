module
public import Aeneas.RustCollections

@[expose] public section
namespace Aeneas.RustInvariant.Tests
open Aeneas.Std alloc.vec Result

variable {α : Type} (P : α → Prop) (xs ys : List α) (i j : Nat) (x y : α)

def Valid (Q : α → Prop) (l : List α) : Prop := ∀ a ∈ l, Q a

example (h : Valid P xs) (hx : P x) (hy : Valid P ys) :
    Valid P (xs.set i x ++ ys) := by
  rust_preserve [Valid]

example (h : j < xs.length) (hne : i ≠ j) :
    (xs.set i x ++ ys)[j]? = xs[j]? := by
  rust_preserve []

example (s t u : Vec α) (k : Usize) (a : s.update k x = ok t)
    (b : t.push y = ok u) (h : Valid P s.val) (hx : P x) (hy : P y) :
    Valid P u.val ∧ u.val[s.val.length]? = some y := by
  rust_preserve [Valid]

example (s : Slice α) (k : Usize) (h : Valid P s.val) (hx : P x) :
    Valid P (s.set k x).val := by
  rust_preserve [Valid]

example (h : Valid P xs) (hx : P x) : Valid P (xs.set i x) := by
  fail_if_success (clear hx; rust_preserve [Valid])
  rust_preserve [Valid]

example (h : j < xs.length) : (xs ++ ys)[j]? = xs[j]? := by
  fail_if_success (clear h; rust_preserve [])
  rust_preserve []

example (h : ∀ (k : Nat) a, xs[k]? = some a → P a) (hx : P x) :
    ∀ (k : Nat) a, (xs.set i x ++ [x])[k]? = some a → P a := by
  rust_preserve []

#print axioms Aeneas.RustInvariant.mem_set
#print axioms Aeneas.RustInvariant.vec_push

end Aeneas.RustInvariant.Tests
