module
public import TaggedReturn
public section

open Aeneas Aeneas.Std Aeneas.Std.WP
namespace tagged_return

/-- The empty loop returns zero. On a positive input abort takes precedence,
    take returns the original counter, and counting down exits with one. -/
theorem select_spec (n : U32) (take abort : Bool) :
    select n take abort ⦃ r =>
      r = if n > 0#u32 then
            (if abort then none else if take then some n else some 1#u32)
          else some 0#u32 ⦄ := by
  have exits : select_loop n take abort ⦃ p =>
      p = if n > 0#u32 then
            (if abort then (none, true, false)
             else if take then (some (some n), false, false)
             else (some (some 1#u32), false, true))
          else (some (some 0#u32), false, true) ⦄ := by
    unfold select_loop
    apply loop.spec_decr_nat (fun x => x.val)
      (fun x => (x > 0#u32 ↔ n > 0#u32) ∧ ((abort || take) = true → x = n))
    · rintro x ⟨positive, original⟩
      simp only [select_loop.body, decide_eq_true_eq]
      split
      · rename_i hx
        have hn := positive.mp hx
        split
        · simp_all
        · split
          · simp_all
          · apply spec_bind (UScalar.sub_spec (x := x) (y := 1#u32) (by scalar_tac))
            rintro y ⟨hy, _⟩
            split
            · simp_all
            · simp_all; scalar_tac
      · rename_i hx
        have hn := mt positive.mpr hx
        simp [hn]
    · simp
  unfold select
  apply spec_bind exits
  intro p hp
  rw [hp]
  split <;> cases abort <;> cases take <;> simp

#print axioms select_spec
end tagged_return
