import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

example : ¬ (∀ (a b c : ℝ), sqrt_mul (sqrt_mul a b) c = sqrt_mul a (sqrt_mul b c)) := by
  push_neg
  use 1, 4, 9
  simp [sqrt_mul]
  -- Goal is now: Real.sqrt (Real.sqrt 1 * 4) * 9 ≠ Real.sqrt 1 * Real.sqrt 4 * 9
  -- Simplify the LHS
  have lhs : Real.sqrt (Real.sqrt ((1:ℝ) * (4:ℝ)) * (9:ℝ)) = Real.sqrt (2 * 9) := by
    simp
    rw [Real.sqrt_mul_self (by norm_num)]

  -- Simplify the RHS
  have rhs : Real.sqrt ((1:ℝ) * Real.sqrt ((4:ℝ) * (9:ℝ))) = Real.sqrt (1 * 6) := by
    simp
    rw [Real.sqrt_mul_self (by norm_num)]

  -- Now show that Real.sqrt 18 ≠ Real.sqrt 6
  intro h
  have h_sq : 18 = 6 := by
    rw [← Real.sq_eq_sq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h
    exact h
  norm_num at h_sq -- Generates 18 = 6
  exact h_sq
