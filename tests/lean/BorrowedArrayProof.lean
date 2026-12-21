module
public import BorrowedArray
public section
open Aeneas Aeneas.Std

namespace borrowed_array

theorem singleton_spec (x : Std.U32) :
    singleton x = .ok (alloc.vec.Vec.from [x] (by simp; scalar_tac)) := by
  simp [singleton, lift, Std.Array.to_slice, Std.Array.make, alloc.slice.Slice.into_vec, alloc.vec.Vec.from]

#print axioms singleton_spec

end borrowed_array
