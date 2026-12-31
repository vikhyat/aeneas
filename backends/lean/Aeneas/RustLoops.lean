module
public import Aeneas.RustGrind
@[expose] public section

namespace Aeneas
open Aeneas.Std Result RustInvert

namespace RustLoops

@[scoped grind →] theorem add {ty} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have eq := UScalar.add_equiv x y
  rw [h] at eq
  exact eq.2.1

@[scoped grind →] theorem sub {ty} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have eq := UScalar.sub_equiv x y
  rw [h] at eq
  exact eq.2.1

end RustLoops

/-- Close a loop body or a single branch after manual induction. Supply
local invariant definitions in brackets. The induction hypothesis is applied
to the exposed recursive call by `grind`. -/
macro "rust_loop_step" " [" es:term,* "]" : tactic =>
  `(tactic| (
    intros
    try simp only [bind_ok_iff, bind_ret_iff, Prod.exists, lift, bind_ok,
                   ok.injEq, ite_eq_iff, $[$es:term],*] at *
    open scoped RustLoops RustCollections in grind))

/-- Prove a universally quantified partial-correctness invariant over a
translated loop. Give fixed parameters to the induction rule. For more
control start with `rust_loop` and finish with `rust_loop_step [inv]`. -/
macro "rust_invariant" " using " rule:term : tactic =>
  `(tactic| (rust_loop using $rule; rust_loop_step []))

end Aeneas
