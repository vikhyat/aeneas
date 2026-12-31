module
public import Aeneas.RustLookup
@[expose] public section
namespace Aeneas.RustFollow
open Aeneas.Std Result WP alloc.vec

variable {α β : Type} [Inhabited α] {i : Usize} {k : α → Result β} {p : β → Prop}

theorem slice {v : Slice α} (bound : i.val < v.length)
    (next : k v.val[i.val]! ⦃ p ⦄) : (v.index_usize i >>= k) ⦃ p ⦄ := by
  apply spec_bind (v.index_usize_spec i bound)
  rintro _ rfl
  simpa only [getElem!_pos v.val i.val bound] using next

theorem vec {v : Vec α} (bound : i.val < v.length)
    (next : k v.val[i.val]! ⦃ p ⦄) : (v.index_usize i >>= k) ⦃ p ⦄ := by
  apply spec_bind (v.index_usize_spec i bound)
  rintro _ rfl
  simpa only [getElem!_pos v.val i.val bound] using next

theorem project {X Y Z : Type} (f : X → Y → Z) (xy : X × Y) :
    Aeneas.Std.uncurry f xy = f xy.1 xy.2 := by cases xy; rfl

/-- Substitute a checked read into the continuation, without introducing
a local name or carrying a proof of the index bound in the expression. -/
macro "rust_follow" : tactic => `(tactic| (
  try simp only [Aeneas.Std.bind_assoc, bind_ok, lift, project]
  first | with_reducible_and_instances apply slice | with_reducible_and_instances apply vec
  · first | assumption | grind [= U32.cast_Usize_val_eq, = U16.cast_Usize_val_eq, = U8.cast_Usize_val_eq]
  try simp only [U32.cast_Usize_val_eq, U16.cast_Usize_val_eq, U8.cast_Usize_val_eq]))
end Aeneas.RustFollow

namespace Aeneas.RustFollow
open Aeneas.Std Result WP alloc.vec

theorem knownSlice {α β : Type} {v : Slice α} {i : Usize} {x : α}
    {k : α → Result β} {p : β → Prop} (read : v.val[i.val]? = some x)
    (next : k x ⦃ p ⦄) : (v.index_usize i >>= k) ⦃ p ⦄ := by
  simpa only [Slice.index_usize, Slice.getElem?_Usize_eq, read, Bind.bind, bind_ok] using next

theorem knownVec {α β : Type} {v : Vec α} {i : Usize} {x : α}
    {k : α → Result β} {p : β → Prop} (read : v.val[i.val]? = some x)
    (next : k x ⦃ p ⦄) : (v.index_usize i >>= k) ⦃ p ⦄ := by
  simpa only [Vec.index_usize, Vec.getElem?_Nat_eq, read, Bind.bind, bind_ok] using next

/-- Use a known optional lookup as both the bound and the returned value. -/
macro "rust_follow" " using " h:ident " [" es:term,* "]" : tactic => `(tactic| (
  try simp only [Aeneas.Std.bind_assoc, bind_ok, lift, project]
  first | with_reducible_and_instances apply knownSlice | with_reducible_and_instances apply knownVec
  · simpa only [U32.cast_Usize_val_eq, U16.cast_Usize_val_eq, U8.cast_Usize_val_eq, $[$es:term],*] using $h:ident))

end Aeneas.RustFollow
