module
public import BorrowedCallback
public section

open Aeneas Aeneas.Std

theorem borrowed_callback.project_spec (x y : U32) :
    borrowed_callback.project (x, y) = Result.ok x := by
  rfl

#print axioms borrowed_callback.project_spec
