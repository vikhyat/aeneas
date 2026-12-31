module
import all Init.Internal.Order.Basic
public import Aeneas

/-!
# Tactics for reasoning about translated Rust

Use `import Aeneas.Rust` to opt in. All automation produces Lean proof
terms. Inverting an observed successful return gives partial correctness,
whereas a weakest-precondition proof must also establish success.
-/

@[expose] public section

section
namespace Aeneas

/-- Rebuild conjunctions and existential postconditions from local frame facts.
A field equality may be blocked until a later fact assigns the entire record.
Retry deferred goals once after using the remaining witnesses. -/
macro "rust_rebuild" : tactic => `(tactic| (
    repeat' first | assumption | rfl | apply And.intro | apply Exists.intro
    all_goals try first | assumption | rfl
  ))

/-- Expose intermediate return values and substitute equalities before rebuilding
a frame postcondition. May leave application-specific obligations. -/
macro "rust_frame" : tactic => `(tactic| (
    try casesm* _ ∧ _, ∃ _, _, _ ∨ _, (_, _) = (_, _)
    all_goals
      subst_vars
      rust_rebuild
  ))
end Aeneas
end

section
open Aeneas Aeneas.Std Result
namespace Aeneas

theorem RustFrame.copied {T : Type} {c : core.marker.Copy T}
    {dst src out : Slice T} (h : core.slice.Slice.copy_from_slice c dst src = ok out) :
    out = src := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h <;> simp at h
  exact h.symm

/-- Check field agreement for state returned via closure captures. Inject
nested products after branch selection, then use local postcondition
definitions to expose equalities and resolve alternative result shapes. -/
macro "rust_writeback" " [" fs:ident,* "]" : tactic =>
  `(tactic| (
    rust_frame
    all_goals try injections
    all_goals subst_vars
    all_goals try unfold $[$fs:ident]*
    all_goals rust_rebuild
    all_goals try first
      | apply RustFrame.copied; assumption
      | solve | left; rust_rebuild
      | solve | right; rust_rebuild
  ))

end Aeneas
end

section
open Aeneas Aeneas.Std Result
namespace Aeneas.RustInvert
noncomputable section

theorem bind_ok_iff {A B : Type} {run : Result A} {f : A → Result B} {b} :
    Aeneas.Std.bind run f = ok b ↔ ∃ a, run = ok a ∧ f a = ok b := by
  cases run <;> simp_all

theorem bind_ret_iff {A B : Type} {run : Result A} {f : A → Result B} {b} :
    (run >>= f) = ok b ↔ ∃ a, run = ok a ∧ f a = ok b := bind_ok_iff

theorem rust_cases {A E : Type} {p : core.result.Result A E → Prop} :
    (∃ r, p r) ↔ (∃ a, p (.Ok a)) ∨ ∃ e, p (.Err e) := by
  constructor
  · rintro ⟨a | e,h⟩
    · exact .inl ⟨a,h⟩
    · exact .inr ⟨e,h⟩
  · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact ⟨_,h⟩

/-- Normalize a successful computation to existential facts about its intermediate results.
Pass the generated functions to unfold and optional local equalities in the brackets. -/
macro "rust_witnesses" h:ident " [" es:term,* "]" : tactic =>
  `(tactic| simp [bind_ok_iff, bind_ret_iff, Prod.exists, Option.exists, rust_cases,
    lift, core.mem.swap, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    $[$es:term],*] at $h:ident)

/-- Expose intermediate results and eliminate equalities from successful Rust computations. -/
macro "rust_invert" h:ident " [" es:term,* "]" : tactic =>
  `(tactic|
    (rust_witnesses $h [$es,*]
     try split at $h:ident <;> rust_witnesses $h [$es,*]
     all_goals
       rust_frame
       all_goals try simp_all only [$[$es:term],*, eq_self, and_self, and_true, true_and]))
end
end Aeneas.RustInvert
end

section
open Aeneas Aeneas.Std

namespace Aeneas

/-- Reading a shifted one tests the shift position, with oversized shifts returning zero. -/
theorem getLsbD_one_shl {w i j : Nat} :
    ((1#w) <<< i).getLsbD j = (decide (i < w) && decide (i = j)) := by
  rw [← BitVec.twoPow_eq, BitVec.getLsbD_twoPow]

/-- Normalize collection updates and reads in a straight-line Aeneas WP.
Supply local definitions of observations in brackets. -/
macro "rust_update" "[" es:term,* "]" : tactic =>
  `(tactic| (
    repeat' step
    all_goals
      try simp_all [Slice.set_val_eq, alloc.vec.Vec.set_val_eq, Nat.exists_lt_succ_right,
                $[$es:term],*]
      try (rw [List.getElem_set]; split)
      all_goals
        try simp_all [BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_one_shl]
        first | omega | grind))

/-- Solve scalar bounds, including reads through a vector or slice update. -/
macro "rust_bounds" : tactic =>
  `(tactic| first | omega | scalar_tac | rust_update [])

end Aeneas
end

section
open Lean Lean.Order Aeneas Aeneas.Std

namespace Aeneas

/-- A postcondition on successful returns is admissible. If the supremum
returns, that return already occurred in the chain. No totality assumption. -/
theorem admissible_of_success {α : Type u} (P : Result α → Prop)
    (silent : ∀ y, (∀ a, y ≠ Result.ok a) → P y) : admissible P := by
  intro c hc h
  by_cases hret : ∃ a, CCPO.csup hc = Result.ok a
  · obtain ⟨a, e⟩ := hret
    rw [e]
    with_unfolding_all
      exact h _ (Data.Coinductive.ITree.csup_ret_mem
        (E := RustEffect) (R := α) (c := c) hc (value := a) e)
  · exact silent _ (fun a e => hret ⟨a,e⟩)

open Lean.Meta Lean.Elab.Tactic

/-- Peel one argument of an invariant which observes only the current call. -/
private meta def peel (goal : MVarId) : MetaM MVarId := goal.withContext do
  let t ← instantiateMVars (← goal.getType)
  unless t.isAppOfArity ``admissible 3 do failure
  let motive := t.appArg!
  let .forallE _ dom _ _ ← whnf (← inferType motive) | failure
  let .forallE _ arg _ _ ← whnf dom | failure
  let pred ← withLocalDeclD `f dom fun f =>
    withLocalDeclD `x arg fun x => do
      let .forallE _ _ rest _ ← whnf (mkApp motive f) | failure
      let fx := mkApp f x
      let h ← kabstract (rest.instantiate1 x) fx
      let inner := mkLambda `r .default (← inferType fx) h
      if inner.containsFVar f.fvarId! then failure
      mkLambdaFVars #[x] inner
  let [child] ← goal.apply (← mkAppM ``admissible_pi_apply #[pred]) | failure
  return (← child.intro1P).2

elab "rust_peel" : tactic => liftMetaTactic1 fun g => some <$> peel g

macro "rust_admissible" : tactic =>
  `(tactic|
    (repeat rust_peel
     apply admissible_of_success
     intro y silent
     repeat intro
     exact False.elim (silent _ (by assumption))))

-- Abstract the call after applying all the loop variables. The induction
-- principle may fix an argument which comes *between* two varying ones.
private meta partial def inferLoopMotive (t call fn : Expr) : MetaM Expr := do
  if (← whnf (← inferType call)).isForall then
    let .forallE n dom rest bi ← whnf t | throwError "expected a quantified loop variable"
    return ← withLocalDecl n bi dom fun x => do
      let body ← inferLoopMotive (rest.instantiate1 x) (mkApp call x) (mkApp fn x)
      mkForallFVars #[x] body
  let body ← kabstract t call.headBeta
  unless body.hasLooseBVar 0 do throwError "missing recursive call in postcondition"
  return body.instantiate1 fn

private meta def setLoopMotive (rule : Expr) (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    let t ← goal.getType
    let motive ← forallBoundedTelescope (← inferType rule) (some 3) fun xs result => do
      unless xs.size == 3 && result.isApp && result.appFn! == xs[0]! do
        throwError "expected an applied fixpoint induction principle"
      let f := result.appArg!
      withLocalDeclD `fn (← inferType f) fun fn => do
        mkLambdaFVars #[fn] (← inferLoopMotive t f fn)
    goal.apply (mkApp rule motive)

/-- Start a partial-correctness proof over a curried result-returning loop.
Supply the generated induction principle with its fixed arguments. -/
elab "rust_loop" " using " principle:term : tactic => withMainContext do
  let rule ← elabTerm principle none
  liftMetaTactic (setLoopMotive rule)
  evalTactic (← `(tactic| rust_admissible))

open Aeneas.Std.WP

/-- Extract a checked return equation alongside its specification. This
lets two differently translated loops share the same successful step. -/
theorem step_witness {α : Type} {m : Result α} {p : α → Prop} (spec : m ⦃ p ⦄) :
    ∃ a, m = .ok a ∧ p a := by
  refine spec_exists (show m ⦃ a => m = .ok a ∧ p a ⦄ from ?_)
  cases m <;> simp_all

/-- Materialize a checked index increment; arithmetic stays a proof obligation. -/
macro "rust_tick " i:term " as " j:ident : tactic => `(tactic|
  (obtain ⟨$j, inc, progress⟩ :=
    step_witness (show $i + 1#usize ⦃ r => r.val = ($i).val + 1 ⦄ from by step; scalar_tac)
   simp only [inc, bind_ok]))

theorem read_result {α : Type} (s : Slice α) (i : Usize) :
    s.index_usize i = .fail .arrayOutOfBounds ∨ ∃ x, s.index_usize i = .ok x := by
  unfold Slice.index_usize
  split <;> simp

/-- Execute a shared slice access. Close the out-of-bounds case only if
both sides propagate the same error. -/
macro "rust_read " s:term " at " i:term " as " v:rcasesPat : tactic =>
  `(tactic|
    (rcases read_result $s $i with failure | ⟨$v, got⟩
     · simp [lift, failure]
     first | simp only [bind_ok, lift, got] | simp [got]))

end Aeneas
end
