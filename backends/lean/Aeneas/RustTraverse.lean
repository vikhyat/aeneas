module
public import Aeneas.RustLoops
public import Aeneas.RustCollections
@[expose] public section
namespace Aeneas
open Aeneas.Std Result RustInvert RustInvariant

/-- Fold successful recursive calls into the induction hypothesis. Keep collection
updates relational so the membership facts are available before recursion. -/
macro "rust_traverse_step" " [" defs:term,* "]" : tactic =>
  `(tactic| (
    intros
    try simp only [bind_ok_iff, bind_ret_iff, Prod.exists, lift, bind_ok,
      ok.injEq, ite_eq_iff, Aeneas.Std.uncurry, $[$defs:term],*] at *
    open scoped RustLoops RustCollections RustOwnership in
      grind [→ mem_set, → vec_push, → List.mem_of_getElem?]))

/-- Generalize the loop inputs and result before fixpoint induction. Leave fixed
arguments in context and apply them to the rule. List predicates to unfold in
brackets. This proves properties conditional on a successful return. -/
macro "rust_traverse " xs:ident+ " using " rule:term " with " "[" defs:term,* "]" : tactic =>
  `(tactic| (
    revert $xs:ident*
    rust_loop using $rule
    rust_traverse_step [$defs,*]))

/-- Split branches only in the final premise, which must be the execution equation. Use the supplied callback
contract as a forward rule for successful intermediate calls. -/
macro "rust_traverse_step" " [" defs:term,* "]" " via " cb:term : tactic =>
  `(tactic| (
    have callback := $cb:term
    try simp only [$[$defs:term],*]
    intros
    rename_i run
    try dsimp only at *
    repeat' split at run
    all_goals rust_traverse_step [$defs,*]))

macro "rust_traverse " xs:ident+ " using " rule:term " with " "[" defs:term,* "]"
    " via " cb:term : tactic =>
  `(tactic| (
    revert $xs:ident*
    rust_loop using $rule
    rust_traverse_step [$defs,*] via $cb:term))

end Aeneas
