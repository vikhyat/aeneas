module
public import Aeneas.Rust
@[expose] public section

section
open Aeneas.Std Result alloc.vec

namespace Aeneas.RustCollections

variable {α : Type u} {i : Usize} {x : α}

section
variable {v dst : Slice α}

@[scoped grind →]
theorem slice_update (h : v.update i x = ok dst) :
    i.val < v.length ∧ dst = v.set i x := by
  unfold Slice.update at h
  split at h <;> simp_all
  grind

@[scoped grind →]
theorem slice_read (h : v.index_usize i = ok x) :
    i.val < v.length ∧ v.val[i.val]? = some x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at h
  split at h <;> simp at h
  subst_vars
  grind

end

section
variable {v dst : Vec α}

@[scoped grind →]
theorem vec_update (h : v.update i x = ok dst) :
    i.val < v.length ∧ dst = v.set i x := by
  unfold Vec.update at h
  split at h <;> simp_all
  grind

@[scoped grind →]
theorem vec_read (h : v.index_usize i = ok x) :
    i.val < v.length ∧ v.val[i.val]? = some x := by
  simp only [Vec.index_usize, Vec.getElem?_Nat_eq] at h
  split at h <;> simp at h
  subst_vars
  grind

end

end Aeneas.RustCollections
end

section
open Aeneas.Std Result
namespace Aeneas.RustOwnership

private theorem loan {α β : Type u} (read : Result α) (back : α → β)
    {p : α × (α → β)} (h : (read >>= fun x => ok (x, back)) = ok p) :
    read = ok p.1 ∧ ∀ x, p.2 x = back x := by
  cases p; cases read <;> simp_all

/-- Read and writeback parts of a successful mutable index. -/
@[scoped grind →] theorem slice_loan {α : Type u} {v : Slice α} {i : Usize}
    {p : α × (α → Slice α)} (h : v.index_mut_usize i = ok p) :
    v.index_usize i = ok p.1 ∧ ∀ x, p.2 x = v.set i x := by
  exact loan (v.index_usize i) (v.set i) h

@[scoped grind →] theorem vec_loan {α : Type u} {v : alloc.vec.Vec α} {i : Usize}
    {p : α × (α → alloc.vec.Vec α)} (h : v.index_mut_usize i = ok p) :
    v.index_usize i = ok p.1 ∧ ∀ x, p.2 x = v.set i x := by
  exact loan (v.index_usize i) (v.set i) h

@[scoped grind →] theorem array_loan {α : Type u} {n : Usize} {v : Std.Array α n} {i : Usize}
    {p : α × (α → Std.Array α n)} (h : v.index_mut_usize i = ok p) :
    v.index_usize i = ok p.1 ∧ ∀ x, p.2 x = v.set i x := by
  exact loan (v.index_usize i) (v.set i) h

attribute [scoped grind =] core.mem.swap core.mem.replace core.option.Option.take
attribute [scoped grind →] RustFrame.copied

end Aeneas.RustOwnership
end

section
namespace Aeneas.RustInvert
open Aeneas.Std Result

/-- Expose successful intermediate calls without splitting the rest of the context.
Leave alternatives as logical disjunctions for the solver to propagate. -/
macro "rust_expose" h:ident " [" es:term,* "]" : tactic =>
  `(tactic| simp only [bind_ok_iff, bind_ret_iff, Prod.exists, lift, core.mem.swap,
     core.result.Result.Insts.CoreOpsTry.branch,
     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
     bind_ok, ok.injEq, ite_eq_iff, $[$es:term],*] at $h:ident)

/-- Prove consequences of a successful result under control-flow assumptions. -/
macro "rust_grind" h:ident " [" es:term,* "]" : tactic =>
  `(tactic| (rust_expose $h [$es,*]; grind only [= Result.ok.injEq]))
end Aeneas.RustInvert
end

namespace Aeneas
open Aeneas.Std Aeneas.Std.WP

/-- Move a propositional goal under the postcondition of a checked call.
The premise proves success as well as the continuation. -/
theorem of_checked_run {α : Type} (m : Result α) {P : Prop}
    (h : m ⦃ r => m = .ok r → P ⦄) : P := by
  obtain ⟨r, eq, k⟩ := step_witness h
  exact k eq

open Lean in
/-- Run a single-result operation from an ordinary proposition, retaining its
execution equation and the facts inferred by `step`. For example,
`rust_run (i % 16#usize : Result Usize) as eq with ⟨r, spec⟩`.
As with `step`, the goal may simplify. Preconditions must follow from the context. -/
macro "rust_run " m:term " as " h:ident " with " "⟨" x:ident "," ns:binderIdent,* "⟩" : tactic =>
  `(tactic| (
    refine of_checked_run $m ?_
    step as ⟨$x:ident, $ns,*⟩
    have $h:ident : $m = Result.ok $x:ident := by assumption))

end Aeneas
