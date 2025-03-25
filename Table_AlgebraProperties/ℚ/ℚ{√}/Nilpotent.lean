import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

--Show no non-zero value will ever become 0
example : ¬ (∃ (a : ℚ), a ≠ 0 ∧ sqrt_mul (a : ℝ) (a : ℝ) = (0 : ℝ)) := by
  push_neg
  intro a
  intro h
  intro h2

  -- Show that the definition equals to zero
  have h_sqrt : Real.sqrt (a * a : ℝ) = 0 := by
    exact h2

  have h_aa_eq_0 : (a * a : ℝ) = 0 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (a * a : ℝ)) (by norm_num)] at h_sqrt
    rw [Real.sq_sqrt (by exact Real.mul_nonneg Real.coe_nonneg Real.coe_nonneg)] at h_sqrt
    exact h_sqrt

  --If this expression is equal to zero, then either of the numbers can equal to 0
  have h_a_eq_0 : (a : ℝ) = 0 := by
    have h_aa : (a * a : ℝ) = a*a := by
      rfl
    rw [mul_eq_zero] at h_aa_eq_0
    cases h_aa_eq_0
    case inl h => exact h
    case inr h => exact h

  --If a is not zero, then return false
  exact h h_a_eq_0
