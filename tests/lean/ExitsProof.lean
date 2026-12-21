module
public import Exits
public section
open Aeneas Aeneas.Std ControlFlow exits
theorem inner_exits (k next : U32) (stop : Bool) (h : decide (k > 0#u32) = true)
    (step : k - 1#u32 = Result.ok next) :
    labeled_loop0_loop0.body stop k = Result.ok
      (if stop then done (next, true, false)
       else if next = 1#u32 then done (next, false, true) else cont next) := by
  simp only [labeled_loop0_loop0.body, h, step, ite_true, bind_ok, decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl
theorem exhausted (k : U32) (h : decide (k > 0#u32) = false) :
    labeled_loop0_loop0.body true k = Result.ok (done (k, false, false)) := by
  simp only [labeled_loop0_loop0.body, h, Bool.false_eq_true, ite_false]
#print axioms inner_exits
#print axioms exhausted

theorem outer_dispatch (n n' k k' : U32) (stop exit again : Bool)
    (h : decide (n > 0#u32) = true) (step : n - 1#u32 = Result.ok n')
    (inner : labeled_loop0_loop0 k stop = Result.ok (k', exit, again)) :
    labeled_loop0.body stop n k = Result.ok
      (if again then cont (n', k') else if exit then done n' else cont (0#u32, k')) := by
  simp only [labeled_loop0.body, h, step, ite_true, bind_ok, inner]
  cases again <;> cases exit <;> rfl
#print axioms outer_dispatch

theorem forward_spec (x y : Bool) :
    forward x y =
      (if x then Result.ok (if y then 7#u32 else 2#u32)
       else if y then 1#u32 + 3#u32 else Result.ok 1#u32) := by
  cases x <;> cases y <;> rfl

#print axioms forward_spec
