import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

-- Define left anticommutative: -(sqrt_mul a b) * b = sqrt_mul a (sqrt_mul b b)

example : ¬ (∀ (a b : ℝ), -sqrt_mul (sqrt_mul a b) b = sqrt_mul a (sqrt_mul b b)) := by
  push_neg
  use 1, 2
  simp [sqrt_mul]

   intro h

  -- We need to show that -(Real.sqrt (Real.sqrt 2 * 2)) = Real.sqrt (Real.sqrt 4)
  -- -(Real.sqrt (Real.sqrt 2 * 2)) = 2
  have h_eq_one : -(Real.sqrt (Real.sqrt 2 * 2)) = 2 := by
    have sqrt_2 : Real.sqrt ((2:ℝ)*(2:ℝ)) = 2 := by norm_num
    rw[sqrt_2]
    exact h

  have sqrt_2_false : (Real.sqrt 2 * 2) = 4 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (Real.sqrt 2 * 2)) (by norm_num)] at h_eq_one
    rw [Real.sq_neg] at h_eq_one
    exact h_eq_one

  -- Real.sqrt 2 has to equal 2
  have sqrt_eq_one : Real.sqrt (2:ℝ) = 2 := by
    linarith
    exact sqrt_2_false
  have sqrt_not_equal : Real.sqrt (2:ℝ) ≠ (2:ℝ) := by norm_num

  -- If 2 = sqrt(2) then this is false so return the exception case
  exact sqrt_not_equal sqrt_eq_one
