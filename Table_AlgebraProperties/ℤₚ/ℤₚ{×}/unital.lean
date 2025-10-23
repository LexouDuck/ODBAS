import Mathlib.Data.ZMod.Basic

theorem zmod_mul_unital (p : ℕ) (a : ZMod p) : a * 1 = a ∧ 1 * a = a := by
  constructor
  · -- Proof that a * 1 = a
    apply ZMod.nat_cast_inj.mp
    simp [Nat.cast_mul, Nat.cast_one]
    exact mul_one a
  · -- Proof that 1 * a = a
    apply ZMod.nat_cast_inj.mp
    simp [Nat.cast_mul, Nat.cast_one]
    exact one_mul a

theorem zmod_mul_unital' (p : ℕ) (a : ZMod p) : a * 1 = a ∧ 1 * a = a := by
  constructor
  · simp
  · simp


-- Define the proposition that addition in ℤₚ is unital (has an identity element).
theorem zmod_add_unital (p : ℕ) (a : ZMod p) : a + 0 = a ∧ 0 + a = a := by
  constructor
  · -- Proof that a + 0 = a
    apply ZMod.nat_cast_inj.mp
    simp [Nat.cast_add, Nat.cast_zero]
    exact add_zero a
  · -- Proof that 0 + a = a
    apply ZMod.nat_cast_inj.mp
    simp [Nat.cast_add, Nat.cast_zero]
    exact zero_add a
theorem zmod_add_unital' (p : ℕ) (a : ZMod p) : a + 0 = a ∧ 0 + a = a := by
  constructor
  · simp
  · simp
