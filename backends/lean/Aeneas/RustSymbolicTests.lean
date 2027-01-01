module
public import Aeneas.RustSymbolic
@[expose] public section
namespace Aeneas.SymbolicTests
open Aeneas.Std Result

abbrev Response := core.result.Result Nat Unit

-- The two stages use different invariants. A disabled update skips both.
def update (prepare commit : Nat → Result Response) (enabled : Bool) (s : Nat) :
    Result Response := do
  if enabled then
    let result ← prepare s
    match result with
    | .Err e => ok (.Err e)
    | .Ok tmp =>
      let answer ← commit tmp
      match answer with
      | .Err e => ok (.Err e)
      | .Ok out => ok (.Ok out)
  else ok (.Ok s)

theorem update_safe (prepare commit : Nat → Result Response) (P Q : Nat → Prop)
    (ready : ∀ a b, prepare a = ok (.Ok b) → P a → Q b)
    (finish : ∀ a b, commit a = ok (.Ok b) → Q a → P b)
    (enabled : Bool) (s t : Nat) (initial : P s)
    (run : update prepare commit enabled s = ok (.Ok t)) : P t := by
  fail_if_success
    clear finish
    have bad : P t := by rust_execute run [update] via [ready]
  rust_execute run [update] via [ready, finish]

-- Propagating an error does not establish that the second stage ran.
example (prepare commit : Nat → Result Response) (s : Nat)
    (_run : update prepare commit true s = ok (.Err ())) : True := by
  fail_if_success
    have bad : ∃ x, commit x = ok (.Err ()) := by
      rust_execute _run [update] via []
  trivial

-- Keep an arbitrary relation to the original state while the current state changes.
def process (stepFn : Nat → Result Nat) (jobs : List Bool) (s : Nat) : Result Nat := do
  match jobs with
  | [] => ok s
  | enabled :: tail =>
    if enabled then
      let next ← stepFn s
      process stepFn tail next
    else process stepFn tail s
partial_fixpoint

theorem process_safe (stepFn : Nat → Result Nat) (R : Nat → Nat → Prop)
    (keep : ∀ a b c, R a b → stepFn b = ok c → R a c)
    (origin : Nat) :
    ∀ jobs s t, R origin s → process stepFn jobs s = ok t → R origin t := by
  rust_induct using process.fixpoint_induct stepFn with [] via [keep]

structure Receipt {S : Type} (f g : S → Result S) (live : S → Prop) (a b z : S) : Prop where
  held : live b
  prepared : f a = ok b
  committed : g b = ok z

example {S : Type} (f g : S → Result S) (live : S → Prop)
    (transfer : ∀ x y, live x → f x = ok y → live y)
    (a z : S) (alive : live a)
    (run : (do let m ← f a; g m) = ok z) :
    ∃ b, Receipt f g live a b z := by
  fail_if_success
    clear transfer
    have bad : ∃ b, Receipt f g live a b z := by rust_execute run [] via []
  rust_execute run [] via [transfer]

#print axioms update_safe
#print axioms process_safe
end Aeneas.SymbolicTests

open Aeneas.Std Result
example (x y : Nat) (h : (do let v ← ok x; ok v) = ok y) : x = y := by
  rust_execute h [] via []

example (x y : Nat) (h : ok x = (ok y : Result Nat)) : x = y ∧ True := by
  constructor
  rust_execute h [] via []
  trivial
