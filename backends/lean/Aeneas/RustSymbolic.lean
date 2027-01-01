module
public import Aeneas.RustTraverse
public import Aeneas.RustCases
@[expose] public section

namespace Aeneas
open Aeneas.Std Result RustInvert RustInvariant

-- Each existential stands for one intermediate machine state. Keep its
-- equation so a contract can relate this version to the previous one.
macro "rust_paths " h:ident " [" defs:term,* "]" : tactic =>
  `(tactic| (
    try simp only [bind_ok_iff, bind_ret_iff, bind_ok, lift, ok.injEq,
      Prod.exists, Option.exists, rust_cases, Prod.mk.injEq, uncurry, ite_eq_iff, core.mem.swap,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      $[$defs:term],*] at $h:ident))

open Lean Elab Tactic in
/-- Follow control flow in one execution equation. Keep sibling states separate.
A limit failure leaves the caller free to divide the proof at a join point. -/
elab "rust_fork " h:ident : tactic => focus do
  let mut queue ← getGoals
  let mut leaves := #[]
  let mut budget := 64
  while !queue.isEmpty do
    let g :: rest := queue | break
    queue := rest
    setGoals [g]
    let split? ← observing? do
      evalTactic (← `(tactic| split at $h:ident))
      getGoals
    match split? with
    | none => leaves := leaves.push g
    | some children =>
      if budget == 0 || queue.length + leaves.size + children.length > 32 then
        throwError "symbolic branch limit reached, split the execution at an intermediate call"
      budget := budget - 1
      queue := children ++ queue
  setGoals leaves.toList

macro "rust_propagate" : tactic =>
  `(tactic| open scoped RustLoops RustCollections RustOwnership in
    grind [→ mem_set, → vec_push, → List.mem_of_getElem?])

/-- Execute a successful computation and propagate the supplied contracts.
Local invariants can be unfolded in the first list. -/
macro "rust_execute " h:ident " [" defs:term,* "]" " via " "[" cs:term,* "]" : tactic => do
  let mut proof ← `(tactic| (
    try simp only [$[$defs:term],*] at *
    rust_fork $h:ident
    all_goals
      first
      | (rust_paths $h:ident []
         first
         | rust_propagate
         | ( -- Recover existential state witnesses from the execution equations
             -- before proving record fields. Matching a predicate first could
             -- bind the witness to an earlier state with the same invariant.
             casesm* _ ∧ _, ∃ _, _
             apply Exists.intro
             repeat apply Exists.intro
             constructor
             repeat' apply And.intro
             all_goals try (change _ = _; assumption)
             all_goals rust_propagate))
      | ((try rust_witnesses $h:ident []); rust_propagate)))
  for c in cs.getElems.reverse do
    proof ← `(tactic| (have := $c:term; $proof:tactic))
  `(tactic| focus $proof:tactic)

macro "rust_induct " "using " rule:term " with " "[" defs:term,* "]" " via " "[" cs:term,* "]" : tactic =>
  `(tactic| (
    rust_loop using $rule
    try simp only [$[$defs:term],*]
    intros
    rename_i run
    rust_execute run [$defs,*] via [$cs,*]))

end Aeneas
