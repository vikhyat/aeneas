module
public import Aeneas.Std.Core.Convert
public import Aeneas.Std.Core.CoreOption
public section

namespace Aeneas.Std

/-- [`Option::ok_or`](https://doc.rust-lang.org/std/option/enum.Option.html#method.ok_or)
    with a mutable success payload. Only the option needs to be returned
    when the borrow ends. -/
@[expose, step_simps]
def core.option.Option.ok_or_mut {T E : Type _} (x : Option T) (e : E) :
    Std.Result (core.result.Result T E × (core.result.Result T E → Option T)) := do
  let r ← core.option.Option.ok_or x e
  .ok (r, fun
    | .Ok value => some value
    | .Err _ => none)

/-- [`Try::branch`](https://doc.rust-lang.org/std/ops/trait.Try.html#tymethod.branch)
    with a mutable result payload. The backward function inverts the
    control-flow constructors, including the uninhabited residual case. -/
@[expose, step_simps]
def core.result.Result.Insts.CoreOpsTry.branch_mut {T E : Type _}
    (r : core.result.Result T E) :
    Std.Result (core.ops.control_flow.ControlFlow (core.result.Result Never E) T ×
      (core.ops.control_flow.ControlFlow (core.result.Result Never E) T → core.result.Result T E)) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  .ok (cf, fun
    | .Continue value => .Ok value
    | .Break (.Err e) => .Err e
    | .Break (.Ok x) => x.casesOn)

end Aeneas.Std
