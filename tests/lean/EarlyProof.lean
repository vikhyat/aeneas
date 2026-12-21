module
public import Early
public section

open Aeneas Aeneas.Std
open WP
namespace early

theorem early_literal_spec (a b : U32) (stop : Bool) :
    early_literal a b stop ⦃ r => r = if stop then 7#u32 else 9#u32 ⦄ := by
  have first : early_literal_loop0 a stop ⦃ flag => flag = stop ⦄ := by
    unfold early_literal_loop0
    apply loop.spec_decr_nat (fun x => x.val) (fun _ => True)
    · intro x _
      unfold early_literal_loop0.body
      split
      · simp_all
      · split
        · simp_all
        · apply spec_bind (UScalar.sub_spec (x := x) (y := 1#u32) (by scalar_tac))
          rintro y ⟨hy, _⟩
          simp
          scalar_tac
    · trivial
  have second : early_literal_loop1 b ⦃ _ => True ⦄ := by
    unfold early_literal_loop1
    apply loop.spec_decr_nat (fun y => y.val) (fun _ => True)
    · intro y _
      unfold early_literal_loop1.body
      split
      · apply spec_bind (UScalar.sub_spec (x := y) (y := 1#u32) (by scalar_tac))
        rintro z ⟨hz, _⟩
        simp
        scalar_tac
      · simp
    · trivial
  unfold early_literal
  apply spec_bind first
  intro flag hflag
  subst flag
  cases stop
  · simp only [Bool.false_eq_true, ite_false]
    apply spec_bind second
    simp
  · simp

#print axioms early_literal_spec
end early
