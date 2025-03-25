import Mathlib.Data.Rat.Basic

variable (a b c : ℚ)

instance : Div ℚ :=
{ div := fun a b => a * (b⁻¹) }

-- The alternative property is (a * b) * b = a * (b * b)
example (a b : ℚ) : (a / b) / b = a / (b / b) := by
  simp [Div.div]
  rw [mul_assoc]
  rw [mul_assoc]
  rw [inv_mul_cancel]
  · simp
  · exact inv_ne_zero b
  rw [div_self]
  · simp
  · exact ne_zero b

example : ¬ ∀ (a b c : ℚ), (a / b) / c = a / (b / c) := by
  push_neg
  use 1, 2, 3
  simp [Div.div]
  have h : (2⁻¹ : ℚ) * (3⁻¹ : ℚ) ≠ (2 * 3⁻¹)⁻¹ := by
    rw [inv_mul]
    simp
    have : (3:ℚ) ≠ 3⁻¹ := by
      norm_num
    exact this
  exact h

example (a b c : ℚ) : (a / b) / c = a / (b / c) := by
  simp [Div.div]
  rw [mul_assoc]
  rw [mul_assoc]
  
