import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

example : ¬ (∃ (e : ℚ), ∀ (a : ℚ), sqrt_mul (a : ℝ) (e : ℝ) = (a : ℝ)) := by
  push_neg
  intro e
  use 2 -- Choose a specific value for `a`.
  simp [sqrt_mul]
  -- Now, we need to show that sqrt(2 * e) ≠ 2 for some e
  intro h
  have h_sq : 2 * (e : ℝ) = 4 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (2 * (e : ℝ))) (by norm_num)] at h
    rw [Real.sq_sqrt (by exact Real.mul_nonneg (by norm_num) Real.coe_nonneg)] at h
    exact h
  -- e = 2
  have e_eq_2 : (e : ℝ) = 2 := by
    rw [mul_comm] at h_sq
    have : (2 : ℝ) ≠ 0 := by norm_num
    exact mul_eq_left_cancel this h_sq

  -- Let a = 1 instead of 2. We will prove it doesn't hold for all a.
  simp [sqrt_mul]
  intro h2
  have h_sq2 : 1 * (e : ℝ) = 1 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (1 * (e : ℝ))) (by norm_num)] at h2
    rw [Real.sq_sqrt (by exact Real.mul_nonneg (by norm_num) Real.coe_nonneg)] at h2
    exact h2
  have e_eq_1 : (e : ℝ) = 1 := by
    rw[one_mul] at h_sq2
    exact h_sq2

  -- Contradiction
  rw[e_eq_2] at e_eq_1
  have : (2:ℝ) ≠ 1 := by norm_num
  exact this e_eq_1
