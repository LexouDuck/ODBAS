import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)

def IsRational (x : ℝ) : Prop := ∃ (p q : ℤ), q ≠ 0 ∧ x = (p : ℝ) / (q : ℝ)

def IsUnipotent (a : ℚ) := sqrt_mul (a : ℝ) (a : ℝ) = (1: ℝ)

-- Prove that sqrt_mul does not have an unipotent element.
example : ¬ (∃ (e : ℚ), ∀ (a : ℚ), sqrt_mul (a : ℝ) (e : ℝ) = (1 : ℝ)) := by
  push_neg
  intro e
  use 2 -- Choose a specific value for `a`.
  simp [sqrt_mul]
  -- Now, we need to show that sqrt(2 * e) ≠ 1 for some e
  intro h
  have h_sq : 2 * (e : ℝ) = 1 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (2 * (e : ℝ))) (by norm_num)] at h
    rw [Real.sq_sqrt (by exact Real.mul_nonneg (by norm_num) Real.coe_nonneg)] at h
    exact h
  -- e = 1/2
  have e_eq_half : (e : ℝ) = (1/2) := by
    rw [mul_comm] at h_sq
    have : (2 : ℝ) ≠ 0 := by norm_num
    exact mul_eq_left_cancel this h_sq

  -- Let a = 8 instead of 2. We will prove it doesn't hold for all a.
  simp [sqrt_mul]
  intro h2
  have h_sq2 : 8 * (e : ℝ) = 1 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (8 * (e : ℝ))) (by norm_num)] at h2
    rw [Real.sq_sqrt (by exact Real.mul_nonneg (by norm_num) Real.coe_nonneg)] at h2
    exact h2
  have e_eq_one_eighth : (e : ℝ) = (1/8) := by
    rw[mul_comm] at h_sq2
    have : (8: ℝ) ≠ 0 := by norm_num
    exact mul_eq_left_cancel this h_sq2

  -- Contradiction
  rw[e_eq_half] at e_eq_one_eighth
  have : ((1/2):ℝ) ≠ (1/8) := by norm_num
  exact this e_eq_one_eighth
