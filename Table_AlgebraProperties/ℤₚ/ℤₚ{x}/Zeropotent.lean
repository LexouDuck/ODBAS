import Mathlib.Data.ZMod.Basic

theorem zmod_add_zeropotent (p : ℕ) (a : ZMod p) : ∃ n : ℕ, n > 0 ∧ (n : ZMod p) * a = 0 := by
  use p
  constructor
  · exact Nat.Prime.pos (Nat.prime_iff_prime_nat.mp (Nat.prime p))
  · apply ZMod.nat_cast_eq_zero.mpr
    simp [Nat.cast_mul]
    rw [Nat.cast_eq_zero]
    exact dvd_mul_right p a.val

theorem zmod_mul_zeropotent_prime (p : ℕ) [hp : Fact (Nat.Prime p)] (a : ZMod p) :
  (∃ n : ℕ, n > 0 ∧ a ^ n = 0) ↔ a = 0 := by
  constructor
  · intro h
    rcases h with ⟨n, hn_pos, hn⟩
    apply ZMod.eq_zero_iff_nat_cast_eq_zero.mpr
    have h' : (a : ZMod p) ^ n = 0 := hn
    apply ZMod.nat_cast_eq_zero.mp
    simp at h'
    exact ZMod.nat_cast_eq_zero.mp h'
  · intro h
    use 1
    constructor
    · exact Nat.one_pos
    · rw [h]
      simp


-- Multiplicatively Zeropotent: In ZMod p when p is composite.

theorem zmod_4_mul_zeropotent_2 : ∃ n : ℕ, n > 0 ∧ (2 : ZMod 4) ^ n = 0 := by
  use 2
  constructor
  · exact Nat.succ_pos 1
  · simp
