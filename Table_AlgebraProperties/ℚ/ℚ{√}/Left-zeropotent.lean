import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

example : ¬ (∀ (a b : ℚ), sqrt_mul (a : ℝ) (b : ℝ) = (0 : ℝ)) := by
  push_neg
  use 1, 1
  simp [sqrt_mul]

  -- Show that Real.sqrt (1 * 1) ≠ 0.
  intro h
  have h_sq : 1 * 1 = 1 := by norm_num

  -- Show that it does not equal to 0
  have h_sqrt_eq_zero : Real.sqrt ((1 : ℝ) * (1 : ℝ)) = 0 := h
  have h_sqrt : Real.sqrt (1:ℝ) = 0 := by
    rw[h_sq] at h_sqrt_eq_zero
    exact h_sqrt_eq_zero

  -- If sqrt is equal to zero, that means squaring the expression is zero.
  have h_1_eq_zero : (1:ℝ) = 0 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (1 * 1 : ℝ)) (by norm_num)] at h_sqrt
    rw [Real.sq_sqrt (by exact Real.mul_nonneg Real.coe_nonneg Real.coe_nonneg)] at h_sqrt
    exact h_sqrt

  -- This can only be true if 1 = 0 and this is false
  have zero_notequal_one : (1:ℝ) ≠ 0 := by norm_num

  -- If 1 = 0 then this is false so return the exception case
  exact zero_notequal_one h_1_eq_zero
