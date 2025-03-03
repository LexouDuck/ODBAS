import Mathlib.Data.Rat.Basic


-- 1. (a * b) * b = a * (b * b)  (where the second argument is repeated)
-- 2. (a * b) * c = a * (b * c)  (the standard associativity property)


-- Case 1:  (a * b) * b = a * (b * b)
example (a b : ℚ) : (a * b) * b = a * (b * b) := by
  rw [mul_assoc]

-- Case 2: (a * b) * c = a * (b * c)
example (a b c : ℚ) : (a * b) * c = a * (b * c) := by
  rw [mul_assoc]
