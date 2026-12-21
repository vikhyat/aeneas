module
public import EscapeValue
public section

open Aeneas Aeneas.Std ControlFlow
namespace escape_value

theorem select_cases (first second : Bool) (n next : U32)
    (positive : (n != 0#u32) = true) (decrement : n - 1#u32 = Result.ok next) :
    select_loop.body first second n =
      (if first then .ok (done 7#u32)
       else if second then .ok (done 11#u32)
       else .ok (cont next)) := by
  simp only [select_loop.body, positive, ite_true, decrement, bind_ok]

theorem exhausted (first second : Bool) :
    select_loop.body first second 0#u32 = .ok (done 13#u32) := by
  rfl

theorem read_step (xs : alloc.vec.Vec (Option U32)) (last : U32)
    (n next : Usize) (positive : (n != 0#usize) = true)
    (decrement : n - 1#usize = Result.ok next) :
    copy_reader_loop.body xs n last = (do
      let item ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option U32)) xs next
      Result.ok (cont (next, item.getD last))) := by
  simp only [copy_reader_loop.body, positive, ite_true, decrement, bind_ok]
  congr 1
  funext item
  cases item <;> rfl

#print axioms select_cases
#print axioms read_step
end escape_value
