module

public import Mathlib.Data.Nat.Init

public section
namespace MockCoefficients

theorem numeralTwo : Nat.AtLeastTwo 2 := by infer_instance
theorem matrixSize : NeZero 2 := by infer_instance

end MockCoefficients
