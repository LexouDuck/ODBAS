import Mathlib.Data.Complex.Basic


-- Prove that complex addition is left semimedial: (a + b) + (c + d) = (a + c) + (b + d)
theorem complex_addition_left_semimedial (a b c d : ℂ) : (a + b) + (c + d) = (a + c) + (b + d) := by
  -- Goal: (a + b) + (c + d) = (a + c) + (b + d)
  rw [Complex.add_assoc] -- a + (b + (c + d)) = (a + c) + (b + d)
  rw [Complex.add_comm b] -- a + (c + b + d) = (a + c) + (b + d)
  rw [Complex.add_assoc] -- (a + c) + (b + d) = (a + c) + (b + d)
  --show left semimedial

theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
