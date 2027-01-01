module
public import Aeneas.RustForward
@[expose] public section

namespace Aeneas.ForwardTests
open Aeneas.Std Result

abbrev Reply := core.result.Result Nat Unit
abbrev Action := Nat → Result Reply

def issue (prepare save : Action) (n : Nat) : Result Reply := do
  let answer ← prepare n
  let gate ← core.result.Result.Insts.CoreOpsTry.branch answer
  match gate with
  | .Continue x => save x
  | .Break err =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Nat (core.convert.FromSame Unit) err

theorem successful {prepare save : Action} {n y : Nat}
    (run : issue prepare save n = ok (.Ok y)) :
    ∃ x, prepare n = ok (.Ok x) ∧ save x = ok (.Ok y) := by
  rust_forward run [issue] via []

theorem propagated {prepare save : Action} {n y : Nat}
    (run : issue prepare save n = ok (.Ok y))
    (p : ∀ x, prepare n = ok (.Ok x) → n ≤ x)
    (s : ∀ x, save x = ok (.Ok y) → x ≤ y) : n ≤ y := by
  rust_forward run [issue] via [successful]

-- A failure can occur before save. A successful outer Result does not
-- imply a successful inner response.
example {prepare save : Action} {n : Nat}
    (_run : issue prepare save n = ok (.Err ())) : True := by
  fail_if_success
    have called : ∃ x, save x = ok (.Err ()) := by
      rust_forward _run [issue] via [successful]
  trivial

example (x : Result Nat) (f : Nat → Result Nat) (n : Nat)
    (run : (x >>= f) = ok n) : ∃ y, x = ok y ∧ f y = ok n := by
  rust_forward run [] via []

example (x : Result Nat) (f : Nat → Result Nat) (n : Nat)
    (run : Aeneas.Std.bind x f = ok n) : ∃ y, x = ok y ∧ f y = ok n := by
  rust_forward run [] via []

-- One contract observes the whole run and a successful subcall.
-- Unfolding in place loses its first trigger.
theorem caller {prepare save : Action} {n y : Nat} {P : Nat → Prop}
    (run : issue prepare save n = ok (.Ok y))
    (commit : ∀ x, issue prepare save n = ok (.Ok y) →
      prepare n = ok (.Ok x) → save x = ok (.Ok y) → P x) :
    ∃ x, prepare n = ok (.Ok x) ∧ P x := by
  rust_forward run [issue] via []

-- Name the selected callback via a separate contract, then join both
-- possible paths before proving the caller's guarantee.
def guarded (arm : Bool) (prepare save : Action) (n : Nat) : Result Reply :=
  if arm then issue prepare save n else ok (.Ok n)

theorem composite {prepare save : Action} {arm : Bool} {n y : Nat}
    (run : guarded arm prepare save n = ok (.Ok y))
    (p : ∀ x, prepare n = ok (.Ok x) → n ≤ x)
    (s : ∀ x, save x = ok (.Ok y) → x ≤ y) : n ≤ y := by
  rust_forward run [guarded] via [successful]

#print axioms composite
#print axioms caller
#print axioms successful
#print axioms propagated
end Aeneas.ForwardTests
