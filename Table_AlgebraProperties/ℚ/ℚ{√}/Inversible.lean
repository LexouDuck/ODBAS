import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.FieldTheory.Rat
import Mathlib.Tactic.Linarith

def sqrt_mul (a b : ℝ) : ℝ := Real.sqrt (a * b)
def IsRational (x : ℝ) : Prop := ∃ (p q : ℤ), q ≠ 0 ∧ x = (p : ℝ) / (q : ℝ)
def HasInverse (a : ℚ) := ∃ (a_inv : ℚ), sqrt_mul (a : ℝ) (a_inv : ℝ) = 1

example : ¬ (∀ (a : ℚ), HasInverse a) := by
  intro h

  have sqrt_2_has_inverse : HasInverse 2 := h 2
  unfold HasInverse at sqrt_2_has_inverse

  -- Then there exists some a_inv such that sqrt(2 * a_inv) = 1.
  rcases sqrt_2_has_inverse with ⟨a_inv, h_inv⟩

  -- Real.sqrt ((2:ℝ) * (a_inv:ℝ)) = 1.
  -- Squaring both sides: 2 * a_inv = 1.
  have h_sq : 2 * (a_inv : ℝ) = 1 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (2 * (a_inv : ℝ))) (by norm_num)] at h_inv
    rw [Real.sq_sqrt (by exact Real.mul_nonneg (by norm_num) Real.coe_nonneg)] at h_inv
    exact h_inv

  -- a_inv = 1/2
  have a_inv_eq_half : (a_inv:ℝ) = 1/2 := by
    rw[mul_comm] at h_sq
    linarith

  have sqrt_8_has_inverse : HasInverse 8 := h 8
  unfold HasInverse at sqrt_8_has_inverse

  -- if 8 has an inverse then there exists some a_inv_2 : ℚ such that sqrt(8:ℝ * a_inv_2:ℝ) = 1.
  rcases sqrt_8_has_inverse with ⟨a_inv_2, h_inv_2⟩

  -- Show sqrt((8:ℝ) * (a_inv_2:ℝ)) = 1
  -- Squaring both sides we get 8 * a_inv_2 = 1
  have h_sq_2 : 8 * (a_inv_2 : ℝ) = 1 := by
    rw [← Real.sq_eq_sq (by exact Real.sqrt_nonneg (8 * (a_inv_2 : ℝ))) (by norm_num)] at h_inv_2
    rw [Real.sq_sqrt (by exact Real.mul_nonneg (by norm_num) Real.coe_nonneg)] at h_inv_2
    exact h_inv_2

  have a_inv2_eq_one_eighth : (a_inv_2 : ℝ) = 1/8 := by
    rw[mul_comm] at h_sq_2
    linarith
