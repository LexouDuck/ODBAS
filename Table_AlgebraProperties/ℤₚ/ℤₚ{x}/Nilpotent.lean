import Mathlib.Data.ZMod.Basic

-- Additively Nilpotent: all elements of ZMod p are additively nilpotent.
theorem zmod_add_nilpotent (p : ℕ) (a : ZMod p) : ∃ n : ℕ, n > 0 ∧ (n : ZMod p) * a = 0 := by
  use p
  constructor
  · exact Nat.Prime.pos (Nat.prime_iff_prime.mp (Nat.prime p))
  · apply ZMod.nat_cast_zmod_eq_zero_iff_dvd.mpr
    simp [Nat.cast_mul]
    rw [ZMod.nat_cast_zmod_val]
    exact dvd_mul_right p a.val

theorem zmod_mul_nilpotent_prime (p : ℕ) [hp : Fact (Nat.Prime p)] (a : ZMod p) :
    (∃ n : ℕ, n > 0 ∧ a ^ n = 0) ↔ a = 0 := by
  constructor
  · intro h
    rcases h with ⟨n, hn_pos, hn⟩
    apply ZMod.eq_zero_iff_dvd_nat_cast.mpr
    have h' : (a : ZMod p) ^ n = 0 := hn
    apply ZMod.nat_cast_zmod_eq_zero_iff_dvd.mp
    simp at h'
    exact ZMod.nat_cast_zmod_eq_zero_iff_dvd.mp h'
  · intro h
    use 1
    constructor
    · exact Nat.one_pos
    · rw [h]
      simp

-- Multiplicatively Nilpotent: In ZMod p when p is composite.
-- Example, 2 is nilpotent in ZMod 4 since 2 * 2 = 4 ≡ 0 mod 4.
theorem zmod_4_mul_nilpotent_2 : ∃ n : ℕ, n > 0 ∧ (2 : ZMod 4) ^ n = 0 := by
  use 2
  constructor
  · exact Nat.succ_pos 1
  · simp
