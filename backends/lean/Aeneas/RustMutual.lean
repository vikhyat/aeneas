module
public import Aeneas.Rust
@[expose] public section

namespace Aeneas

/-- Supply the invariants in declaration order and the current arguments
of the chosen entry point. The fixed parameters go with the induction rule.
Every admissibility proof must succeed before the steps are exposed. -/
macro "rust_mutual" " using " rule:term " with " "[" motives:term,+ "]"
    " at " "[" args:term,* "]" : tactic => do
  let mut proof := rule
  for motive in motives.getElems do
    proof ← `($proof:term $motive:term)
  -- The generated rule groups all admissibility premises before the steps.
  for _ in motives.getElems do
    proof ← `($proof:term ?_ ?_)
  for arg in args.getElems do
    proof ← `($proof:term $arg:term)
  let mut script ← `(tactic| refine $proof:term)
  for _ in motives.getElems do
    script ← `(tactic| ($script:tactic; focus rust_admissible))
  `(tactic| focus $script:tactic)

end Aeneas
