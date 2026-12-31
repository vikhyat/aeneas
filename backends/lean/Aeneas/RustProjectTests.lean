module
public import Aeneas.RustProject
@[expose] public section

namespace Aeneas.ProjectTests
open Aeneas.Std Result

structure State where
  used : Nat
  cap : Nat

def Within (n cap : Nat) : Prop := n ≤ cap
def Valid (s : State) : Prop := Within s.used s.cap
def Updated (s t : State) : Prop := s.cap = t.cap ∧ Valid t

structure Ready (s : State) : Prop where
  valid : Valid s

def borrow (s : State) : Result (Nat × (Nat → State)) :=
  ok (s.used, fun x => {s with used := x})

def adjust (n : Nat) : Result Nat := ok (n / 2)

def run (s : State) : Result State := do
  let (x, put) ← borrow s
  let y ← adjust x
  ok (put y)

theorem borrowed {s n put} (h : borrow s = ok (n, put)) :
    n = s.used ∧ ∀ m, put m = {s with used := m} := by
  simp [borrow] at h
  grind

theorem adjusted {s n} (valid : Within s.used s.cap)
    (h : adjust s.used = ok n) : Updated s {s with used := n} := by
  simp [adjust] at h
  unfold Updated Valid Within
  unfold Within at valid
  grind

theorem ready {s t} (h : Updated s t) : Ready t := ⟨h.2⟩

theorem preserved (s t : State) (good : Ready s) (h : run s = ok t) : Ready t := by
  fail_if_success
    have wrong : s.used = t.used := by
      rust_project h [run] from good via [borrowed, adjusted, ready]
  rust_project h [run] from good via [borrowed, adjusted, ready]

#print axioms preserved
end Aeneas.ProjectTests
