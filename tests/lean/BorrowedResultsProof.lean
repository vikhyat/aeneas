module
public import BorrowedResults
public section

open Aeneas Aeneas.Std
namespace borrowed_results

theorem tagged_spec (x : Option U32) :
    tagged x = Result.ok (x.map (fun n => (n, true))) := by
  cases x <;> simp [tagged, tagged.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32PairShared2U32Bool,
    tagged.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32PairShared2U32Bool.call_once]

theorem field_spec (x : Option (U32 × U32)) (right : Bool) :
    field x right = Result.ok (x.map (fun p => if right then p.2 else p.1)) := by
  rcases x with _ | ⟨a, b⟩ <;> cases right <;> simp [field, field.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PairU32U32Shared2U32,
    field.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PairU32U32Shared2U32.call_once]

#print axioms tagged_spec
#print axioms field_spec
end borrowed_results
