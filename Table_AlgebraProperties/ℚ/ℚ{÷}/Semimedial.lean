import Mathlib.Data.Rat.Basic

variable (a b c : ℚ)

instance : Div ℚ :=
{ div := fun a b => a * (b⁻¹) }

-- Right Semimedial Property (Right Alternative): (a * b) * b = a * (b * b)
example : ¬ ∀ (a b : ℚ), (a / b) / b = a / (b * b) := by
  push_neg
  use 1, 2
  simp [Div.div]
  -- Goal is now 1 * 2⁻¹ * 2⁻¹ ≠ 1 * (2 * 2)⁻¹
  have h : (2⁻¹ : ℚ) * (2⁻¹ : ℚ) ≠ (2 * 2)⁻¹ := by
    simp
    have : (4:ℚ)⁻¹ ≠ (4:ℚ) := by
      norm_num
    exact this
  exact h

-- A form of semimediality that looks more associative-like: (a * b) * c = a * (b * c)
example : ¬ ∀ (a b c : ℚ), (a / b) / c = a / (b * c) := by
  push_neg
  use 1, 2, 3
  simp [Div.div]
  have h : (2⁻¹ : ℚ) * (3⁻¹ : ℚ) ≠ (2 * 3)⁻¹ := by
    rw [inv_mul]
    simp
    have : (6:ℚ)⁻¹ ≠ (6:ℚ) := by
      norm_num
    exact this
  exact h
