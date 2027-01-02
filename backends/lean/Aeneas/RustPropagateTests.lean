module
public import Aeneas.RustPropagate
@[expose] public section
namespace Aeneas.PropagateTests
open Aeneas.Std Result

structure Frame where
  owner : Nat
  contents : Nat

abbrev Read := Frame → Result (Bool × Frame)
abbrev Write := Frame → Nat → Result Frame

structure Contracts (read : Read) (write : Write) (live : Frame → Prop) : Prop where
  fetched : ∀ a b x, live a → read a = ok (x,b) → live b ∧ b.owner = a.owner
  written : ∀ a b n, live a → write a n = ok b → live b ∧ b.owner = a.owner

def program (read : Read) (write : Write) (a : Frame) (n : Nat) : Result Frame := do
  let (flag,b) ← read a
  let c ← if flag then write b n else ok b
  write c n

theorem preserved {read : Read} {write : Write} {live : Frame → Prop}
    (laws : Contracts read write live) (a out : Frame) (n : Nat) (valid : live a)
    (run : program read write a n = ok out) :
    live out ∧ out.owner = a.owner := by
  rust_callbacks run [program] via [laws]

example {read : Read} {write : Write} {live : Frame → Prop}
    (laws : Contracts read write live) (a out : Frame) (n : Nat) (valid : live a)
    (run : program read write a n = ok out) :
    live out ∧ out.owner = a.owner := by
  fail_if_success rust_callbacks run [program] via [laws.fetched]
  rust_callbacks run [program] via [laws.fetched, laws.written]

example {read : Read} {write : Write} {live : Frame → Prop}
    (_laws : Contracts read write live) (a out : Frame) (n : Nat) (valid : live a)
    (run : program read write a n = ok out) :
    live out ∧ out.owner = a.owner := by
  fail_if_success rust_forward run [program] via []
  rust_callbacks run [program] via []

#print axioms preserved
end Aeneas.PropagateTests
