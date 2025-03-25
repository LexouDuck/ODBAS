import Mathlib.Data.Rat.Basic

def div (a b : ℚ) : ℚ := a / b
example (a b : ℚ) (hb : b ≠ 0) : div (div a b) b = div a (b * b) := by
  simp [div]
  rw [div_eq_mul_inv]
  rw [div_eq_mul_inv]
  rw [div_eq_mul_inv]
  rw [mul_assoc]
  rw [inv_mul_cancel hb]
  rw [mul_one]
  norm_num

example (a b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) : div (div a b) c = div a (b * c) := by
  simp [div]
  rw [div_eq_mul_inv]
  rw [div_eq_mul_inv]
  rw [div_eq_mul_inv]
  rw [mul_assoc]
  rw [inv_mul_cancel hb]
  rw [mul_one]
  norm_num

-- Test for the right alternative property (a / b) / b = a / (b / b)
example : ¬ ∀ (a b : ℚ), (b ≠ 0) → (div (div a b) b = div a (div b b)) := by
  push_neg
  use 1, 1
  intro h
  simp [div] at h
  have : 1 / 1 / 1 = 1 / (1 / 1) := h (by norm_num)
  simp at this

  -- These are all true, so a property of `ℚ` holds
-- Testing the divisibility equation : (a/b) / c = a / (b / c )
example : ¬ ∀ (a b c : ℚ), (b ≠ 0) → (c ≠ 0) → (div (div a b) c = div a (div b c)) := by
  push_neg
  use 1, 1, 1
  intro h
  simp [div] at h
  have : 1 / 1 / 1 = 1 / (1 / 1) := h (by norm_num) (by norm_num)
  simp at this
example (x y z : ℚ) (hy : y ≠ 0) (hz : z ≠ 0) : x / y / z ≠ x / (y / z) := by
  use 1, 1, 2
  simp [div]
  field_simp
