import Mathlib.Data.ZMod.Basic

theorem zmod_mul_is_alternative {p : ℕ} (a b : ZMod p) :
    a * (a * b) = (a * a) * b ∧ (a * b) * b = a * (b * b) := by
  constructor
  · rw [mul_assoc]
  · rw [mul_assoc]
