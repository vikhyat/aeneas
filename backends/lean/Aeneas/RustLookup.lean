module
public import Aeneas.RustCollections
@[expose] public section

namespace Aeneas.RustLookup
open Aeneas.Std alloc.vec Result

/-- Use observed successful reads to instantiate invariants about list elements.
Supply translated functions and local invariant definitions in brackets. -/
macro "rust_lookup" h:ident " [" es:term,* "]" : tactic =>
  `(tactic| (
    try rust_expose $h [$es,*]
    try simp only [Slice.getElem_Nat_eq, Vec.getElem_Nat_eq, $[$es:term],*] at *
    open scoped Aeneas.RustCollections in
      grind [= U8.cast_Usize_val_eq, = U16.cast_Usize_val_eq, = U32.cast_Usize_val_eq,
        = UScalar.cast_val_mod_pow_of_inBounds_eq,
        → List.mem_of_getElem?, = List.getElem?_eq_some_iff]))

end Aeneas.RustLookup
