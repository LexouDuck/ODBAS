import Mathlib.Data.Rat.Basic

variable (a b c : ℚ)

instance : Div ℚ :=
{ div := fun a b => a * (b⁻¹) }

-- The Jordan Identity property is (a * b) * b = a * (b * b)
-- This is false: (a/b)/b ≠ a/(b/b)
example : ¬ ∀ (a b : ℚ), (a / b) / b = a / (b / b) := by
  push_neg
  use 1, 2
  simp [Div.div]
  -- Goal is now 1 * 2⁻¹ * 2⁻¹ ≠ 1 * (2 * 2⁻¹)⁻¹
  have h : (2⁻¹ : ℚ) * (2⁻¹ : ℚ) ≠ (2 * 2⁻¹)⁻¹ := by
    simp
    have : (4:ℚ) ≠ 1 := by
      norm_num
    rw [inv_one]
    norm_num
    exact this
  exact h

-- The Jordan Identity property is (a * b) * c = a * (b * c)
-- This is false: (a/b)/c ≠ a/(b/c)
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
