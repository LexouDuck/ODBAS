mport Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

-- Check if the idempotent property holds: a * a = a.
-- That is, sqrt(a * a) = a.  This is NOT true for all rationals.

example : ¬ (∀ (a : ℚ), sqrt_mul (a : ℝ) (a : ℝ) = (a : ℝ)) := by
  push_neg
  use 4 -- Choose a value for `a`.
  simp [sqrt_mul]
  -- Goal is now: Real.sqrt (4 * 4) ≠ 4
  intro h
  have h_sq : 4 * 4 = 16 := by norm_num
  have h_sqrt_16_eq_4 : Real.sqrt (16:ℝ) = 4 := by norm_num
  exact h_sqrt_16_eq_4
