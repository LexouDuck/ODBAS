import Mathlib.Data.Rat.Basic

-- Show that (a * b) * b = a * (b * b) for all a, b ∈ ℚ.
example (a b : ℚ) : (a * b) * b = a * (b * b) := by
  -- Goal: (a * b) * b = a * (b * b)

  -- Apply the associativity of multiplication: (x * y) * z = x * (y * z)
  -- This case, x = a, y = b, and z = b.  So, (a * b) * b = a * (b * b)

  -- mul_assoc: ∀ (a b c : ℚ), (a * b) * c = a * (b * c)
  rw [mul_assoc]

  -- Goal: a * (b * b) = a * (b * b)


-- Show that (a * b) * c = a * (b * c) for all a, b, c ∈ ℚ.
example (a b c : ℚ) : (a * b) * c = a * (b * c) := by
  -- Goal: (a * b) * c = a * (b * c)

  -- Apply the associativity of multiplication: (x * y) * z = x * (y * z)
  -- In our case, x = a, y = b, and z = c.  So, (a * b) * c = a * (b * c)

  -- mul_assoc: ∀ (a b c : ℚ), (a * b) * c = a * (b * c)
  rw [mul_assoc]

  -- Goal: a * (b * c) = a * (b * c)
