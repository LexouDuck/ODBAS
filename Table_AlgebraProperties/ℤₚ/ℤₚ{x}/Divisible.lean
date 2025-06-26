import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

theorem zmod_prime_divisibility (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p) (ha : a ≠ 0) :
  ∃ k : ZMod p, b = a * k := by
  -- Since a ≠ 0, a has a multiplicative inverse.
  have hinv : ∃ ainv : ZMod p, a * ainv = 1 := by
    apply exists_mul_eq_one
    exact ha
  -- We can prove that (ainv * b) * a = b to show b is divisible by a.
  rcases hinv with ⟨ainv, hainv⟩
  use (ainv * b)
  rw [mul_assoc]
  rw [hainv]
  simp


-- In ZMod p with p prime, only 0 is divisible by 0.
theorem zmod_prime_divisibility_zero (p : ℕ) [Fact (Nat.Prime p)] (b : ZMod p) :
  (∃ k : ZMod p, b = 0 * k) ↔ b = 0 := by
  constructor
  · intro h
    rcases h with ⟨k, hk⟩
    rw [zero_mul k] at hk
    exact hk
  · intro h
    use 0
    rw [zero_mul 0]
    exact h
