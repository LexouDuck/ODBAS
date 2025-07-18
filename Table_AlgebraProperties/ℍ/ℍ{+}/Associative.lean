import Mathlib.Algebra.Quaternion

theorem quaternion_add_assoc (a b c : Quaternion) : (a + b) + c = a + (b + c) := by
  exact add_assoc a b c
