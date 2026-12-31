module
public import Aeneas.RustCases
@[expose] public section
namespace Aeneas.CasesTests
open Aeneas.Std Result

abbrev Answer := core.result.Result Nat Unit

def applyBoth (f g : Nat → Result Answer) (n : Nat) : Result Answer := do
  let a ← f n
  match a with
  | .Err e => ok (.Err e)
  | .Ok x =>
    let b ← g x
    match b with
    | .Err e => ok (.Err e)
    | .Ok y => ok (.Ok y)

theorem preserves (P : Nat → Prop) (f g : Nat → Result Answer)
    (hf : ∀ i j, P i → f i = ok (.Ok j) → P j)
    (hg : ∀ i j, P i → g i = ok (.Ok j) → P j)
    (n m : Nat) (start : P n) (run : applyBoth f g n = ok (.Ok m)) : P m := by
  unfold applyBoth at run
  rust_unbind run as ⟨(x | _),firstCall,run⟩, ⟨(y | _),secondCall,run⟩
  grind

-- When the observed result is an error, the first callback may have failed.
example (f g : Nat → Result Answer) (n : Nat)
    (_run : applyBoth f g n = ok (.Err ())) : True := by
  fail_if_success
    have bad : ∃ x, f n = ok (.Ok x) := by
      unfold applyBoth at _run
      rust_unbind _run as ⟨(x | _),firstCall,_run⟩
      all_goals grind
  trivial

#print axioms preserves
end Aeneas.CasesTests
