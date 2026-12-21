module
public import Mixed
public section

open Aeneas Aeneas.Std ControlFlow
namespace mixed

theorem both_paths (stop take : Bool) (out count next : U32)
    (positive : (count != 0#u32) = true)
    (decrement : count - 1#u32 = Result.ok next) :
    mixed_loop.body count stop take out =
      (if take && stop then Result.ok (done out) else do
        let x ← (if take then 2#u32 else 3#u32) + 5#u32
        Result.ok (cont (next, stop, take, x))) := by
  simp only [mixed_loop.body, positive, ite_true, decrement, bind_ok]
  cases stop <;> cases take <;> rfl

theorem exhausted (stop take : Bool) (out : U32) :
    mixed_loop.body 0#u32 stop take out = .ok (done out) := by
  rfl

theorem break_before_push (xs : alloc.vec.Vec U32) (n next : U32)
    (positive : (n != 0#u32) = true) (decrement : n - 1#u32 = Result.ok next) :
    append_loop.body xs n true true = .ok (done (xs, true)) := by
  simp only [append_loop.body, positive, ite_true, decrement, bind_ok]

theorem continue_before_push (xs : alloc.vec.Vec U32) (n next : U32)
    (positive : (n != 0#u32) = true) (decrement : n - 1#u32 = Result.ok next) :
    skip_append_loop.body xs n true true = .ok (cont (xs, next, true, true)) := by
  simp only [skip_append_loop.body, positive, ite_true, decrement, bind_ok]

theorem append_fallthrough (xs : alloc.vec.Vec U32) (n next : U32) (take stop : Bool)
    (positive : (n != 0#u32) = true) (decrement : n - 1#u32 = Result.ok next)
    (fallthrough : (take && stop) = false) :
    append_loop.body xs n take stop = (do
      let ys ← alloc.vec.Vec.push xs (if take then 10#u32 else 20#u32)
      Result.ok (cont (ys, next, take, stop))) := by
  simp only [append_loop.body, positive, ite_true, decrement, bind_ok]
  cases take <;> cases stop <;> first | rfl | cases fallthrough

theorem skip_append_fallthrough (xs : alloc.vec.Vec U32) (n next : U32) (skip take : Bool)
    (positive : (n != 0#u32) = true) (decrement : n - 1#u32 = Result.ok next)
    (fallthrough : (take && skip) = false) :
    skip_append_loop.body xs n skip take = (do
      let ys ← alloc.vec.Vec.push xs (if take then 10#u32 else 20#u32)
      Result.ok (cont (ys, next, skip, take))) := by
  simp only [skip_append_loop.body, positive, ite_true, decrement, bind_ok]
  cases take <;> cases skip <;> first | rfl | cases fallthrough

#print axioms append_fallthrough
#print axioms skip_append_fallthrough
#print axioms break_before_push
#print axioms continue_before_push
#print axioms both_paths
#print axioms exhausted
end mixed
