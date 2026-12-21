module
public import Aeneas.Std.MutableResult
public section

open Aeneas.Std
namespace MutableResultProof

/-- Return the restored option and any error propagated by the branch. -/
def update {T E : Type} (x : Option T) (err : E) (f : T → T) :
    Result (Option T × Option E) := do
  let (r, restoreOption) ← core.option.Option.ok_or_mut x err
  let (cf, restoreResult) ← core.result.Result.Insts.CoreOpsTry.branch_mut r
  match cf with
  | .Continue value =>
    .ok (restoreOption (restoreResult (.Continue (f value))), none)
  | .Break (.Err e) =>
    .ok (restoreOption (restoreResult (.Break (.Err e))), some e)
  | .Break (.Ok impossible) => impossible.casesOn

theorem update_some {T E : Type} (value : T) (err : E) (f : T → T) :
    update (some value) err f = .ok (some (f value), none) := by
  simp [update, core.option.Option.ok_or_mut, core.result.Result.Insts.CoreOpsTry.branch_mut,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem update_none {T E : Type} (err : E) (f : T → T) :
    update none err f = .ok (none, some err) := by
  simp [update, core.option.Option.ok_or_mut, core.result.Result.Insts.CoreOpsTry.branch_mut,
    core.result.Result.Insts.CoreOpsTry.branch]

#print axioms update_some
#print axioms update_none
end MutableResultProof
