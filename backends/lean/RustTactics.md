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
* [Aeneas.RustLookup](Aeneas/RustLookupTests.lean) uses a successful
  result equation. Try `rust_lookup r [read]` where `r` records the
  result and `read` is the function to unfold. Include definitions of
  relevant invariants in the list for dependent indices.
* [Aeneas.RustChain](Aeneas/RustChainTests.lean) proves weakest
  preconditions for chains of checked reads. Try `rust_chain [follow]`
  when the context supplies bounds for each successive index.
* [Aeneas.RustFollow](Aeneas/RustFollowTests.lean) advances a weakest
  precondition through a read, leaving the continuation for you. Use
  `rust_follow` with a bound or `rust_follow using known []` with a
  successful list lookup. Supply equalities in the brackets to align
  the index with the lookup. This keeps the named result available
  when the next step depends on it.
* [Aeneas.RustTraverse](Aeneas/RustTraverseTests.lean) proves a loop
  invariant from its initial value and a successful execution.
  Try `rust_traverse at run with [bounded]` to infer the induction
  rule and its arguments from a successful call. Generalize computed
  inputs first. For explicit control,
  `rust_traverse i v out using fill.fixpoint_induct limit with [bounded]`
  generalizes the changing inputs and result, applies fixpoint induction
  and proves preservation across checked collection updates. Leave fixed
  inputs such as `limit` on the induction rule. Add `via preserves` to
  use a callback contract and split nested branches in the execution
  equation. Put that equation last. If the induction motive needs manual
  setup, follow `rust_loop` with `rust_traverse_step [inv] via preserves`.
  These rules do not prove that the loop terminates or returns success.
* [Aeneas.RustRecur](Aeneas/RustRecurTests.lean) applies a recursive
  theorem to an execution equation. Use `rust_recur walk_end at rest [Valid]`
  to match the next call and discharge invariant and arithmetic premises.
  For well-founded recursion try `decreasing_by rust_decrease []`.
* [Aeneas.RustCases](Aeneas/RustCasesTests.lean) takes apart a chain of
  successful calls. For example,
  `rust_unbind run as ⟨x, firstCall, run⟩, ⟨y, secondCall, run⟩`
  keeps both intermediate equations and simplifies the remaining
  computation. Reuse the name of the execution equation at each step.
  A pattern such as `⟨(x | _), firstCall, run⟩` splits an inner result
  into success and error cases. Only contradictory branches disappear.

### Symbolic execution

Import `Aeneas.RustSymbolic` and open `Aeneas`. Given an equation
`run : program s = .ok out`, use
`rust_execute run [program, Inv] via [callback_preserves]`.
Supply definitions to unfold and proved contracts for opaque calls.
Use `via []` when the local context suffices. For a recursive function,
`rust_induct using f.fixpoint_induct arg with [Inv] via [step_preserves]`
first applies the generated induction rule. The invariant must be stated
in the goal. See [examples and negative tests](Aeneas/RustSymbolicTests.lean).

The tactic splits control flow in the execution equation, retains equations
for intermediate results, and uses `grind` to propagate facts along each
path. It retries with explicit witnesses when needed. This proves properties
of successful executions. It cannot infer termination or rule out failure
from a success hypothesis. The branch explorer stops at 32 paths or 64
splits. If that happens, prove a helper about an intermediate call and use
it as a contract. To inspect goals, run `rust_fork run`, then
`rust_paths run []` and `rust_propagate` separately.

### State and record invariants

* Import `Aeneas.RustProject` for
  `rust_project run [body] from good via [borrowed, adjusted, ready]`.
  Here `good` proves a named invariant on the input record. The tactic
  inspects that invariant's constructors and the named contracts. When
  a predicate on the state unfolds to one on its fields, it exposes
  the connection to `grind` and uses the contracts as forward rules.
  See [the record example](Aeneas/RustProjectTests.lean).
* Import `Aeneas.RustState` for
  `rust_state Prod.fst unfolding [process] via [step_preserves]`.
  This proves that a successful `StateT S (Except E)` action preserves
  an observation of the state, here the first component of a pair.
  It composes contracts through bind, pure, throw, branches and list
  mapM. Concrete read/write sequences can reduce together when a
  write depends on the exact value just read. The traversal is bounded at 128 steps. Give a contract for an
  intermediate computation to split larger proofs. See [examples and
  boundary tests](Aeneas/RustStateTests.lean).

### Delayed branches

Import `Aeneas.RustForward` for
`rust_forward run [body] via [contract]`. If a match is hidden inside a
chain of successful calls, an early split can miss it. This tactic
normalizes the listed definitions and Rust question-mark operations.
It first tries bounded simplification. If needed, it keeps the caller
equation available for contracts that also need a callee result.
It uses forward rules in `grind` to expose each successful bind as it
becomes available, for both `>>=` and `Aeneas.Std.bind`. User rules
are named theorems. The generation limit is 16. Only the outer success
is decomposed, so a Rust error value still needs its own branch.
See [examples and a negative control](Aeneas/RustForwardTests.lean).


### Witnesses and API changes

When the ordinary proof search fails, `rust_execute` can use execution
equations to choose existential witnesses before proving their record
invariants. It still needs contracts for opaque operations.
For slice reads use `rust_follow` or a direct split on the index bound.
For closure writebacks try `grind [preserves, → RustFrame.copied]`,
where `preserves` is your postcondition. The separate `rust_read` and
`rust_writeback` macros were removed.

### Mutually recursive loops

Import `Aeneas.RustMutual` when the generated induction principle
takes one invariant for each member of a recursive group. For example,

```lean
rust_mutual using row.fixpoint_induct with
  [(fun f => ∀ x n, returns (x ≤ ·) (f x n)),
   (fun f => ∀ n y k, returns (y ≤ ·) (f n y k))] at [a, b]
```

List invariants in the order of the rule, with fixed arguments applied
to the rule and varying inputs after `at`. This discharges the side
conditions for reasoning inductively about successful calls. You still
prove the preservation step for each function. Proving that a call
always succeeds requires a separate termination argument. See
[tests with two and three functions](Aeneas/RustMutualTests.lean).

### Callback invariants

Import `Aeneas.RustPropagate` and try
`rust_callbacks run [program] via []` on a successful call. The tactic
inspects proof records in the local context for fields about successful
returns. It passes those facts to the same branch and bind reasoning used
by `rust_forward`. For example, the [ownership test](Aeneas/RustPropagateTests.lean)
derives the intermediate state's validity and uses it as the precondition
for the next write, even if a conditional write was skipped.

Use `via [laws.read, laws.write]` to select specific fields, or
`via [laws]` to project all the proof fields of that record. Discovery
looks only one level deep. If a callback is higher order, provide a
specialized theorem or lambda with the same operation and arguments
as the call. For large records prefer explicit facts to limit proof search.
This tactic doesn't infer missing contracts or guarantee termination.
