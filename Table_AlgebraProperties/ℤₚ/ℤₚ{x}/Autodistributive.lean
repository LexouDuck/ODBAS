import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

theorem zmod_mul_not_left_autodistrib (p : ℕ) (a b c : ZMod p) :
    ¬(a * (b * c) = (a * b) * (a * c)) ∨ (a = 1) ∨ (a = 0) := by
  by_cases ha0 : a = 0
  · right; right; exact ha0
  by_cases ha1 : a = 1
  · right; left; exact ha1
  left
  intro h
  -- Specialize to b = 1
  have h_b1 : a * (1 * c) = (a * 1) * (a * c) := by
    rw [mul_one, one_mul]
    exact h
  simp only [mul_one, one_mul] at h_b1
  
  -- Now we have: a * c = a * (a * c)
  -- Multiply both sides by a⁻¹ on the left
  have h_inv : a⁻¹ * (a * c) = a⁻¹ * (a * (a * c)) := by rw [h_b1]
  
  -- Simplify using multiplicative inverse properties
  simp only [mul_assoc, inv_mul_cancel_left ha0] at h_inv
  
  -- Now we have: c = a * c
  -- Multiply both sides by c⁻¹ on the right (if c ≠ 0)
  by_cases hc0 : c = 0
  · -- Case c = 0
    rw [hc0, mul_zero, mul_zero] at h_b1
    have : a = 1 := by
      apply_fun (· * a⁻¹) at h_b1
      simp only [mul_zero, mul_assoc, inv_mul_cancel_left ha0] at h_b1
      exact h_b1.symm
    exact ha1 this
  · -- Case c ≠ 0
    apply_fun (· * c⁻¹) at h_inv
    simp only [mul_assoc, mul_inv_cancel_right hc0] at h_inv
    exact ha1 h_inv.symm

theorem zmod_2_mul_autodistrib_0 (a : ZMod 2) : (0 : ZMod 2) * (a * a) = (0 * a) * (0 * a) := by
  simp

theorem zmod_2_mul_autodistrib_1 (a : ZMod 2) : (1 : ZMod 2) * (a * a) = (1 * a) * (1 * a) := by
  simp
