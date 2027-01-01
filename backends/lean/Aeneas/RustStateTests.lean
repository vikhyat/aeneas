module
public import Aeneas.RustState
@[expose] public section
namespace Aeneas.RustStateTests
open RustState

abbrev Action := StateT (Nat × Nat) (Except String)
def Stable {A : Type} (action : Action A) :=
  ∀ s a t, action.run s = .ok (a,t) → t.1 = s.1

def process (step : Nat → Action Nat) (xs : List Nat) (ready : Bool) : Action Nat := do
  if !ready then throw "not ready"
  let values ← xs.mapM fun x => do
    let y ← step x
    if y == 0 then throw "empty"
    pure (y + 1)
  return values.length

theorem processStable (step : Nat → Action Nat) (safe : ∀ n, Stable (step n))
    (xs : List Nat) (ready : Bool) : Stable (process step xs ready) := by
  fail_if_success
    clear safe
    rust_state Prod.fst unfolding [process] via []
  rust_state Prod.fst unfolding [process] via [safe]

example (n : Nat) : Stable (pure n) := by
  rust_state Prod.fst unfolding [] via []

example : True := by
  fail_if_success
    have bad : Stable (set (0,0) : Action Unit) := by
      rust_state Prod.fst unfolding [] via []
  trivial

def record (xs : List Nat) : Action Nat := do
  let ys ← xs.mapM fun n => do
    let old ← get
    set (old.1, old.2 + n)
    modify fun s => (s.1, s.2 + n)
    modifyGet fun s => (old.2, (s.1, s.2 + 1))
  return ys.length

theorem recordStable (xs : List Nat) : Stable (record xs) := by
  rust_state Prod.fst unfolding [record] via []

-- Writing to the observed component must leave a proof obligation.
example : True := by
  fail_if_success
    have bad : Stable (modify fun s => (s.1 + 1, s.2)) := by
      rust_state Prod.fst unfolding [] via []
  trivial

#print axioms recordStable
#print axioms processStable
end Aeneas.RustStateTests

-- 127 uses of a rule plus one assumption should exactly fill the budget.
namespace Aeneas.RustStateTests.Budget
open RustState
set_option maxHeartbeats 1000000
abbrev A := StateT Nat (Except Unit) Nat
variable (tick : Nat → A) (step : ∀ n, Preserves id (tick n) → Preserves id (tick (Nat.succ n)))
example (start : Preserves id (tick 0)) : Preserves id (tick 127) := by
  rust_state id unfolding [] via [step]
/-- error: state traversal exceeded 128 steps -/
#guard_msgs in
example (start : Preserves id (tick 0)) : Preserves id (tick 128) := by
  rust_state id unfolding [] via [step]
end Aeneas.RustStateTests.Budget
