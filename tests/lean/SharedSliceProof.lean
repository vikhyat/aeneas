module
public import SharedSlice
public section

open Aeneas Aeneas.Std ControlFlow
namespace shared_slice

theorem disabled (tag : Str) (n next : Usize) (seen : Bool)
    (positive : (n != 0#usize) = true) (dec : n - 1#usize = Result.ok next) :
    search_loop.body false tag n seen = .ok (cont (next, seen)) := by
  simp [search_loop.body, positive, dec]

theorem exhausted (tag : Str) (enabled seen : Bool) :
    search_loop.body enabled tag 0#usize seen = .ok (done seen) := by
  rfl

-- The two write-backs have to compose in reverse call order.
abbrev Rows := std.collections.hash.map.HashMap Usize (alloc.vec.Vec Item)
  std.hash.random.RandomState alloc.alloc.Global

theorem insert_step (rows : Rows) (n next : Usize)
    (positive : (n != 0#usize) = true) (dec : n - 1#usize = Result.ok next) :
    insert_loop.body rows n = (do
      let (entry, put) ← std.collections.hash.map.HashMap.entry core.cmp.EqUsize
        Usize.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher rows next
      let (items, setItems) ← std.collections.hash.map.EntryAKVGlobal.or_default
        (alloc.vec.Vec.Insts.CoreDefaultDefault Item) entry
      let items ← alloc.vec.Vec.push items Item.Empty
      Result.ok (cont (put (setItems items), next))) := by
  simp only [insert_loop.body, positive, ite_true, dec, bind_ok]

#print axioms disabled
#print axioms insert_step
end shared_slice
