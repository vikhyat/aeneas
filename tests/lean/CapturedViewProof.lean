module
public import CapturedView
public section

open Aeneas Aeneas.Std
namespace captured_view

theorem roundtrip (x : Std.U32) : capture x = .ok (some x) := by
  rfl

#print axioms roundtrip
end captured_view
