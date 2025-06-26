import Mathlib.Data.ZMod.Basic


-- Commutativity of addition in ℤₚ: a + b = b + a
theorem zmod_add_comm (p : ℕ) (a b : ZMod p) : a + b = b + a := by
  apply ZMod.nat_cast_inj.mp
  simp [Nat.cast_add]
  exact add_comm a b


-- Commutativity of multiplication in ℤₚ: a * b = b * a
theorem zmod_mul_comm (p : ℕ) (a b : ZMod p) : a * b = b * a := by
  apply ZMod.nat_cast_inj.mp
  simp [Nat.cast_mul]
  exact mul_comm a b
