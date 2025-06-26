import Mathlib.Data.ZMod.Basic


-- Idempotent elements for addition in ℤₚ are only 0.
theorem zmod_add_idempotent_zero (p : ℕ) : (0 : ZMod p) + 0 = 0 := by
  simp


-- Idempotent elements for addition in ℤₚ are only 0.
theorem zmod_add_idempotent_only_zero (p : ℕ) (a : ZMod p) (h : a + a = a) : a = 0 := by
  apply ZMod.eq_zero_iff_nat_cast_eq_zero.mpr
  have h' : a + a = a := h
  have h'' : (a + a) - a = a - a := by rw [h']
  have h''' : a = 0 := by
    simp at h''
    exact h''
  exact h'''
-- Idempotent elements for multiplication in ℤₚ are 0 and 1.
theorem zmod_mul_idempotent_zero (p : ℕ) : (0 : ZMod p) * 0 = 0 := by
  simp
-- Idempotent elements for multiplication in ℤₚ are 0 and 1.
theorem zmod_mul_idempotent_one (p : ℕ) : (1 : ZMod p) * 1 = 1 := by
  simp
