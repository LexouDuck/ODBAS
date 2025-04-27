import Mathlib.Data.Complex.Basic

--  a + (b + c) = (a + b) + (a + c) or (b + c) + a = (b + a) + (c + a)

-- Prove that (a + b) + b = a + (b + b) for all a, b ∈ ℂ.  This holds due to associativity:
theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

-- Prove that (a + b) + c = a + (b + c) for all a, b, c ∈ ℂ.  This holds due to associativity:
theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
