import Mathlib.Data.Complex.Basic

-- Prove that complex addition satisfies the Jordan identity: (a + b) + a = a + (b + a)
theorem complex_addition_jordan (a b : ℂ) : (a + b) + a = a + (b + a) := by
  --Goal: (a + b) + a = a + (b + a)
  rw [Complex.add_assoc] -- a + (b + a) = a + (b + a)


-- Prove that (a + b) + b = a + (b + b) for all a, b ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

-- Prove that (a + b) + c = a + (b + c) for all a, b, c ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
