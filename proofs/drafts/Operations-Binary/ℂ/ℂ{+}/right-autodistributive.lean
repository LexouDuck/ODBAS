import Mathlib.Data.Complex.Basic

theorem complex_addition_not_right_autodistributive : ¬ (∀ a b c : ℂ, (b + c) + a = (b + a) + (c + a)) := by
  push_neg
  use 0, 1, 1
  have h : ((1 : ℂ) + 1) + 0 = (1 + 0) + (1 + 0) := by
    norm_num
  intro h'
  simp at h'
  norm_num at h'
  linarith


-- Prove that (a + b) + b = a + (b + b) for all a, b ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_ab (a b : ℂ) : (a + b) + b = a + (b + b) := by
  rw [Complex.add_assoc]

-- Prove that (a + b) + c = a + (b + c) for all a, b, c ∈ ℂ. This holds due to associativity:
theorem complex_addition_associative_abc (a b c : ℂ) : (a + b) + c = a + (b + c) := by
  exact Complex.add_assoc a b c
