module
public import Aeneas.RustTraverse
@[expose] public section
namespace Aeneas
open Aeneas.Std Result RustInvert

/-- Peel successive binds from a successful return, retaining equations for
callbacks. Each pattern names the result, its equation and the remaining
run (reuse the original name for the remaining run).
Nested alternatives that propagate an incompatible error are eliminated. -/
macro "rust_unbind " h:ident " as " pats:rcasesPat,+ : tactic => do
  let steps ← pats.getElems.mapM fun pat =>
    `(tactic| all_goals
        obtain $pat:rcasesPat := bind_ret_iff.mp $h:ident <;>
        (try simp at $h:ident) <;>
        try contradiction)
  `(tactic| focus ($steps:tactic*))

end Aeneas
