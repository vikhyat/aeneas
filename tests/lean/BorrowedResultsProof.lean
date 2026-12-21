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
theorem alternating_spec (bit : Bool) :
    (do
      let a ← alternating bit
      Result.ok a.val) = Result.ok [!bit, bit, !bit] := by
  cases bit <;> simp [alternating, core.array.from_fn_state, core.array.from_fn.run,
      Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq,
      alternating.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut] <;> simp [StateT.run, Functor.map]

theorem returned_state (bit : Bool) :
    (do
      let (_, state) ← core.array.from_fn_state 3#usize
        alternating.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool bit
      Result.ok state) = Result.ok (!bit) := by
  cases bit <;> simp [core.array.from_fn_state, core.array.from_fn.run,
      Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq,
      alternating.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut] <;> simp [StateT.run, Functor.map]

open WP

/-- Both loops terminate. Only an early return can preserve a nonzero input. -/
theorem sequential_spec (a b : U32) (stop : Bool) :
    sequential a b stop ⦃ r => r = if stop then a else 0#u32 ⦄ := by
  have first : sequential_loop0 a stop ⦃ p =>
      if p.2 then stop = true ∧ p.1 = a else stop = false ∨ a = 0#u32 ⦄ := by
    unfold sequential_loop0
    apply loop.spec_decr_nat (fun x => x.val) (fun x => stop = true → x = a)
    · intro x hx
      unfold sequential_loop0.body
      split
      · split
        · simp_all
        · apply spec_bind (UScalar.sub_spec (x := x) (y := 1#u32) (by scalar_tac))
          rintro y ⟨hy, _⟩
          simp_all
          scalar_tac
      · cases stop <;> simp_all
        scalar_tac
    · simp
  unfold sequential
  apply spec_bind first
  rintro ⟨x, exit⟩ h
  cases exit
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    unfold sequential_loop1
    apply loop.spec_decr_nat (fun y => y.val) (fun _ => True)
    · intro y _
      unfold sequential_loop1.body
      split
      · apply spec_bind (UScalar.sub_spec (x := y) (y := 1#u32) (by scalar_tac))
        rintro z ⟨hz, _⟩
        simp
        scalar_tac
      · rcases h with h | h <;> simp_all <;> scalar_tac
    · trivial
  · simp_all

#print axioms alternating_spec
#print axioms returned_state
#print axioms sequential_spec
end borrowed_results
