import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

-- Prove that NOT (∀ (a b : ℚ), sqrt_mul a b = -sqrt_mul b a).
-- This means finding a counterexample where sqrt(a * b) ≠ -sqrt(b * a).

example : ¬ (∀ (a b : ℚ), sqrt_mul (a : ℝ) (b : ℝ) = -sqrt_mul (b : ℝ) (a : ℝ)) := by
  push_neg
  use 1, 1  -- Choose a specific value for a and b.
  simp [sqrt_mul]

  -- Now we must show that Real.sqrt (1 * 1) ≠ -Real.sqrt (1 * 1)
  intro h

  -- We can simplify this because we know 1*1 is equal to 1
  have one_mul_one : (1:ℝ)*(1:ℝ) = 1 := by norm_num

  have sqrt_1_eq_neg_sqrt_1 : Real.sqrt (1:ℝ) = - Real.sqrt (1:ℝ) := by
    rw[one_mul_one] at h
    rw[one_mul_one] at h
    exact h

  have one_eq_neg_one : (1:ℝ) = - (1:ℝ) := by
    have sqrt_eq_one: Real.sqrt (1:ℝ) = (1:ℝ) := by norm_num
    rw[sqrt_eq_one] at sqrt_1_eq_neg_sqrt_1
    rw[sqrt_eq_one] at sqrt_1_eq_neg_sqrt_1
    exact sqrt_1_eq_neg_sqrt_1

  have two_eq_0 : (2:ℝ) = (0:ℝ) := by
    linarith
    exact one_eq_neg_one

  -- This can only be true if 2 = 0 and this is false
  have zero_notequal_two : (2:ℝ) ≠ (0:ℝ) := by norm_num

  -- If 2 = 0 then this is false so return the exception case
  exact zero_notequal_two two_eq_0
