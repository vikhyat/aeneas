module
public import OptionalUpdate
public section
open Aeneas Aeneas.Std
namespace optional_update

theorem update_spec (x : Option U32) (v : U32) :
    update x v = .ok (match x with
      | some _ => (.Ok (), some v)
      | none => (.Err cell.Error.Empty, none)) := by
  cases x <;>
    simp [update, borrow, core.option.Option.ok_or_mut, core.result.Result.Insts.CoreOpsTry.branch_mut,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

#print axioms update_spec

theorem update_by_value_spec (x : Option U32) (v : U32) :
    update_by_value x v = .ok (match x with
      | some _ => (.Ok (), some v)
      | none => (.Err cell.Error.Empty, none)) := by
  cases x <;>
    simp [update_by_value, core.option.Option.ok_or_mut,
      core.result.Result.Insts.CoreOpsTry.branch_mut,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

#print axioms update_by_value_spec

theorem update_then_fail_spec (x : Option U32) (v : U32) :
    update_then_fail x v = .ok (match x with
      | some _ => (.Err cell.Error.Empty, some v)
      | none => (.Err cell.Error.Empty, none)) := by
  cases x <;>
    simp [update_then_fail, forward, core.option.Option.ok_or_mut,
      core.result.Result.Insts.CoreOpsTry.branch_mut,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

#print axioms update_then_fail_spec
end optional_update
