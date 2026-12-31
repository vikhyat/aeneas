module
public import Aeneas.RustLoops
@[expose] public section
namespace Aeneas
open Aeneas.Std Result

/-- Discharge a measure or invariant after a successful checked increment or
decrement. Expose the supplied invariant definitions before reasoning. -/
macro "rust_decrease" " [" es:term,* "]" : tactic =>
  `(tactic| (
    try simp_wf
    try simp only [$[$es:term],*] at *
    open scoped RustLoops RustCollections in grind))

/-- Match a recursive theorem's execution premise against the given successful
run first. This can infer the next cursor even when its bound occurs earlier
in the theorem and the conclusion does not mention it. -/
macro "rust_recur " rule:term " at " h:ident " [" es:term,* "]" : tactic =>
  `(tactic| (
    apply ($rule:term)
    all_goals try exact $h:ident
    all_goals first | assumption | rust_decrease [$[$es:term],*]))

end Aeneas
