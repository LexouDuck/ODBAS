import Mathlib.Data.Rat.Basic

-- Show that (a * b) * b = a * (b * b) for all a, b ∈ ℚ.
example (a b : ℚ) : (a * b) * b = a * (b * b) := by
  rw [mul_assoc]

-- Show that (a * b) * c = a * (b * c) for all a, b, c ∈ ℚ.
example (a b c : ℚ) : (a * b) * c = a * (b * c) := by
  rw [mul_assoc]
