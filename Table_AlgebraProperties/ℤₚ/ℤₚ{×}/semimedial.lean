import Mathlib.Data.ZMod.Basic

theorem zmod_mul_semimedial (p : ℕ) (a b c d : ZMod p) : (a * b) * (c * d) = (a * c) * (b * d) := by
  apply ZMod.nat_cast_inj.mpr
  simp [Nat.cast_mul]
  rw [mul_comm b c]
  exact mul_assoc a c (b * d)
