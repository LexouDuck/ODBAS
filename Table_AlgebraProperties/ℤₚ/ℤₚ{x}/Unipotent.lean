import Mathlib.Data.ZMod.Basic

-- All elements in ℤₚ are additively unipotent
theorem zmod_add_unipotent (p : ℕ) (a : ZMod p) : ∃ n : ℕ, n > 0 ∧ (n : ZMod p) * a = 0 := by
  use p
  constructor
  · exact Nat.Prime.pos (Nat.prime_iff_prime.mp (Nat.prime p))
  · apply ZMod.nat_cast_zmod_eq_zero_iff_dvd.mpr
    simp [Nat.cast_mul]
    rw [ZMod.nat_cast_zmod_val]
    exact dvd_mul_right p a.val

-- All elements in ℤ₃ are multiplicatively unipotent
theorem zmod_3_mul_unipotent (a : ZMod 3) : ∃ n : ℕ, n > 0 ∧ a ^ n = 1 := by
  match a with
  | 0 =>
    use 1
    constructor
    · exact Nat.one_pos
    · simp
  | 1 =>
    use 1
    constructor
    · exact Nat.one_pos
    · simp
  | 2 =>
    use 2
    constructor
    · exact Nat.succ_pos 1
    · simp
    done
