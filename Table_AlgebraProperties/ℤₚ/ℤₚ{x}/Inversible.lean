import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Basic


-- Additive Inverses: Every element in ℤₚ has an additive inverse.
theorem zmod_add_has_inverses (p : ℕ) (a : ZMod p) : ∃ b : ZMod p, a + b = 0 ∧ b + a = 0 := by
  use -a  -- Use the negation of 'a' as the inverse.
  constructor
  · -- a + (-a) = 0
    simp
  · -- (-a) + a = 0
    simp


-- Multiplicative Inverses: Only elements coprime to p have multiplicative inverses.
theorem zmod_mul_has_inverses (p : ℕ) [hp : Fact (Nat.Prime p)] (a : ZMod p) (ha : a ≠ 0) :
    ∃ b : ZMod p, a * b = 1 ∧ b * a = 1 := by
  -- Since p is prime and a ≠ 0, a is coprime to p.
  let a_nat : ℕ := a.val
  have hcoprime : Nat.Coprime a_nat p := by
    apply Nat.coprime_of_not_dvd
    intro h
    apply ha
    apply ZMod.nat_cast_zmod_eq_zero_iff_dvd.mpr
    exact h
  -- Use Bezout's identity to find x and y such that a*x + p*y = 1.
  have hbezout := Nat.exists_mul_add_eq_gcd_of_coprime hcoprime
  rcases hbezout with ⟨x, y, h⟩
  have hgcd : a_nat * x + p * y = 1 := h
  -- Show that x is the inverse of a in ZMod p.
  use x
  constructor
  · -- a * x = 1 (mod p)
    apply ZMod.nat_cast_eq_nat_cast_iff.mpr
    simp [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [hgcd]
    simp
  · -- x * a = 1 (mod p)
    apply ZMod.nat_cast_eq_nat_cast_iff.mpr
    simp [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [hgcd]
    simp

theorem zmod_mul_has_inverses_non_prime (p : ℕ) (a : ZMod p) (ha : Nat.Coprime a.val p) :
    ∃ b : ZMod p, a * b = 1 ∧ b * a = 1 := by
  -- Use Bezout's identity to find x and y such that a*x + p*y = 1.
  have hbezout := Nat.exists_mul_add_eq_gcd_of_coprime ha
  rcases hbezout with ⟨x, y, h⟩
  have hgcd : a.val * x + p * y = 1 := h
  -- Show that x is the inverse of a in ZMod p.
  use x
  constructor
  · -- a * x = 1 (mod p)
    apply ZMod.nat_cast_eq_nat_cast_iff.mpr
    simp [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [hgcd]
    simp
  · -- x * a = 1 (mod p)
    apply ZMod.nat_cast_eq_nat_cast_iff.mpr
    simp [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [hgcd]
    simp
