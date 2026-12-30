import Mathlib.Tactic.Linarith
import Odbas.ExactRoots

/-! a², a³ and a⁴: what does not depend on the exponent. -/

namespace Odbas.NumberPowers

/-- 2, 2ⁿ, (2ⁿ)ⁿ… goes up, and so never comes back to 2ⁿ. -/
theorem not_potent {n : ℕ} (n2 : 2 ≤ n) : ¬ Unary.Potent (fun a : ℕ => a ^ n) := fun h => by
  have up : ∀ k, 2 ^ n < Unary.power (fun a : ℕ => a ^ n) 2 (k + 2) := fun k => by
    induction k with
    | zero =>
      show 2 ^ n < (2 ^ n) ^ n
      have := Nat.pow_lt_pow_right (Nat.one_lt_two_pow (by omega : n ≠ 0)) n2
      calc 2 ^ n = (2 ^ n) ^ 1 := (pow_one _).symm
        _ < (2 ^ n) ^ 2 := Nat.pow_lt_pow_right (Nat.one_lt_two_pow (by omega)) (by decide)
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_right (by positivity) n2
    | succ k ih => exact ih.trans_le (Nat.le_self_pow (by omega) _)
  obtain ⟨k, h⟩ := h 2
  exact (up k).ne' h

/-- Between 1ⁿ = 1 and 2ⁿ ≥ 4, there is no room for 2. -/
theorem not_two {n : ℕ} (n2 : 2 ≤ n) (b : ℕ) : b ^ n ≠ 2 := fun h => by
  rcases Nat.lt_or_ge b 2 with l | l
  · interval_cases b
    · rw [zero_pow (by omega)] at h; omega
    · rw [one_pow] at h; omega
  · have := Nat.pow_le_pow_left l n
    have := Nat.pow_le_pow_right (n := 2) (by decide) n2
    omega
theorem not_two_int {n : ℕ} (n2 : 2 ≤ n) (b : ℤ) : b ^ n ≠ 2 := fun h =>
  not_two n2 b.natAbs (by rw [← Int.natAbs_pow, h]; rfl)
theorem not_two_rat {n : ℕ} (n2 : 2 ≤ n) : ∀ b : ℚ, b ^ n ≠ 2 :=
  ExactRoots.whole (by omega) (not_two_int n2)

end Odbas.NumberPowers
