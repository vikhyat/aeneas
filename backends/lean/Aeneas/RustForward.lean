module
public import Aeneas.RustSymbolic
@[expose] public section

namespace Aeneas
open Aeneas.Std Result

/-- Only a successful bind establishes that its continuation ran. -/
theorem RustForward.bind {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : (r >>= f) = ok b) : ∃ a, r = ok a ∧ f a = ok b :=
  RustInvert.bind_ret_iff.mp h

-- Generated code uses both the concrete bind and the Monad projection.
-- Their different heads need separate E-matching patterns.
theorem RustForward.concrete {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : Aeneas.Std.bind r f = ok b) : ∃ a, r = ok a ∧ f a = ok b :=
  RustInvert.bind_ok_iff.mp h

/-- Normalize Rust's question-mark control flow, then use successful calls as
forward triggers. This lets Lean open a bind inside a match only after the
surrounding branch has been selected. Keep the original equation too:
caller contracts can require it alongside a callee's result. -/
macro "rust_forward " h:ident " [" defs:term,* "]" " via " "[" rules:ident,* "]" : tactic => do
  let finish ← `(tactic| grind (gen := 16) [→ RustForward.bind, → RustForward.concrete, $[→ $rules:ident],*])
  `(tactic| focus (solve
    | simp (maxSteps := 256) [$[$defs:term],*] at $h:ident ⊢
    | (have path := $h:ident
       try simp only [core.result.Result.Insts.CoreOpsTry.branch,
         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
         bind_ok, lift, $[$defs:term],*] at path
       -- Keep just one copy in the common case so grind does not expand
       -- the same bind chain twice.
       all_goals first | clear $h:ident; $finish:tactic | $finish:tactic)))

end Aeneas
