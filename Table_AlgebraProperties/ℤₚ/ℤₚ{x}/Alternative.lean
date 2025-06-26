import Mathlib.Data.ZMod.Basic

theorem zmod_mul_is_alternative (p : ℕ) (a b : ZMod p) : a * (a * b) = (a * a) * b ∧ (a * b) * a = a * (b * a) := by
  constructor
  · apply ZMod.nat_cast_inj.mp
    simp [Nat.cast_mul]
    exact mul_assoc a a b
  · apply ZMod.nat_cast_inj.mp
    simp [Nat.cast_mul]
    exact mul_assoc a b a
