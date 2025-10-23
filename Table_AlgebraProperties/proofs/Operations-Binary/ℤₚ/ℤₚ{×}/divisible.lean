import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

theorem zmod_prime_divisibility (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p) (ha : a ≠ 0) :
    ∃ k : ZMod p, b = a * k := by
  -- Since p is prime and a ≠ 0, a has a multiplicative inverse
  have hinv := ZMod.exists_mul_inv_eq_one a ha
  rcases hinv with ⟨ainv, hainv⟩
  -- Take k = a⁻¹ * b
  use ainv * b
  -- Calculation: a * (a⁻¹ * b) = (a * a⁻¹) * b = 1 * b = b
  rw [mul_assoc, hainv, one_mul]

theorem zmod_prime_divisibility_zero (p : ℕ) [Fact (Nat.Prime p)] (b : ZMod p) :
    (∃ k : ZMod p, b = 0 * k) ↔ b = 0 := by
  constructor
  · intro ⟨k, hk⟩
    rw [zero_mul] at hk
    exact hk
  · intro hb
    use 0
    rw [zero_mul, hb]
