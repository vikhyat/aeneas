# Reasoning about translated Rust

These opt-in modules import `Aeneas.RustGrind`. Lean checks the resulting
proofs. Import only the modules you use. The linked test files show the
required namespaces, successful proofs and missing-premise checks.

First decide what the theorem promises. A weakest-precondition goal
`m ⦃ x => P x ⦄` requires success. A hypothesis `m = ok x` lets you reason
about a successful execution, even when some inputs may fail or diverge.

* [Aeneas.RustSpecs](Aeneas/RustSpecsTests.lean) consumes one call in a
  sequence. Given a theorem about the first call, use
  `rust_call spec as ⟨x, eq, facts⟩` to prove the rest with the return
  value, execution equation and postcondition in scope. It tries assumption
  and arithmetic for the preconditions. With a successful run `h`, use
  `rust_call spec at h as ⟨x, eq, facts⟩`. This form also accepts a theorem
  conditional on success and rebinds `h` to the remaining computation.
* [Aeneas.RustBranches](Aeneas/RustBranchesTests.lean) handles conditional
  computations. Try `rust_branches [f]` on a weakest-precondition goal.
  For manual control, unfold the function and use `rust_join` on a bind.
  It separates safety of the branches from one proof of the continuation
  with the exact return equation. Solving that proof can still require
  exploring combinations of branches.
* [Aeneas.RustCollections](Aeneas/RustCollectionsTests.lean) provides
  `rust_preserve [Valid]` for predicates over collection contents. Give it
  definitions to unfold or use `rust_preserve []` on a direct goal. It
  reasons about successful reads, updates and pushes. You still need
  evidence that new entries satisfy the invariant.
* [Aeneas.RustLoops](Aeneas/RustLoopsTests.lean) applies fixpoint induction
  to an invariant supplied by the theorem statement. Try
  `rust_invariant using walk.fixpoint_induct cap` with fixed parameters
  instantiated. For individual branches, use `rust_loop_step [inv]`.
  Successful unsigned additions and subtractions yield arithmetic facts.
  These can also prove a supplied termination measure decreases. A proof
  conditional on a successful return alone does not establish termination.
