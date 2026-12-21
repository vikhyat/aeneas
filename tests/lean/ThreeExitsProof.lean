module
public import ThreeExits
public section

open Aeneas Aeneas.Std Aeneas.Std.WP
namespace three_exits

/-- An empty loop ignores both flags. Otherwise return takes priority over
    the labeled break, and only the normal path counts down to zero. -/
theorem select_spec (n : U32) (escape abort : Bool) :
    select n escape abort ⦃ r =>
      r = if n > 0#u32 then
            (if abort then 7#u32 else if escape then 11#u32 else 13#u32)
          else 13#u32 ⦄ := by
  have exits : select_loop n escape abort ⦃ p =>
      p = if n > 0#u32 then (abort, !abort && escape) else (false, false) ⦄ := by
    unfold select_loop
    apply loop.spec_decr_nat (fun x => x.val)
      (fun x => (abort || escape) = true → x = n)
    · intro x hx
      unfold select_loop.body
      split
      · split
        · simp_all
        · split
          · simp_all
          · apply spec_bind (UScalar.sub_spec (x := x) (y := 1#u32) (by scalar_tac))
            rintro y ⟨hy, _⟩
            simp_all
      · cases abort <;> cases escape <;> simp_all
    · simp
  unfold select
  apply spec_bind exits
  intro p hp
  rw [hp]
  split <;> cases abort <;> cases escape <;> simp

#print axioms select_spec
end three_exits
