module
public import Aeneas.RustSpecs
@[expose] public section

open Aeneas Aeneas.Std Result WP
variable (f : Nat → Result Nat) (spec : ∀ n, 0 < n → f n ⦃ r => n < r ⦄)
include spec

example (i : Nat) (hi : i > 0) :
    (f i >>= fun x => f x >>= fun y => ok y) ⦃ r => i + 2 ≤ r ⦄ := by
  rust_call spec as ⟨x, ex, hx⟩
  rust_call spec as ⟨y, ey, hy⟩
  simp; omega

example (i r : Nat) (hi : i > 0) (h : (f i >>= fun x => f x >>= fun y => ok y) = ok r) :
    i + 2 ≤ r := by
  rust_call spec at h as ⟨x, ex, hx⟩
  rust_call spec at h as ⟨y, ey, hy⟩
  simp at h; omega

example (i r : Nat) (h : (f i >>= fun x => ok x) = ok r) : f i = ok r := by
  fail_if_success rust_call spec at h as ⟨x, ex, hx⟩
  rust_grind h []

example (i : Nat) (other : f i = ok i) :
    (f i >>= fun x => ok x) ⦃ r => i = r ⦄ := by
  fail_if_success rust_call spec as ⟨x, ex, hx⟩
  simp [other]

omit spec in
example (partialSpec : ∀ n r, f n = ok r → n < r) (i r : Nat)
    (h : (f i >>= fun x => f x >>= fun y => ok y) = ok r) :
    ∃ x, f i = ok x ∧ f x = ok r ∧ i < x ∧ x < r := by
  rust_call partialSpec at h as ⟨x, ex, hx⟩
  rust_call partialSpec at h as ⟨y, ey, hy⟩
  simp at h
  subst r
  exact ⟨x, ex, ey, hx, hy⟩
