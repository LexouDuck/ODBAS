import Mathlib.Data.ZMod.Basic


-- All elements in ℤₚ are additively unipotent
theorem zmod_add_unipotent (p : ℕ) (a : ZMod p) : ∃ n : ℕ, n > 0 ∧ (n : ZMod p) * a = 0 := by
  use p
  constructor
  · exact Nat.Prime.pos (Nat.prime_iff_prime_nat.mp (Nat.prime p))
  · apply ZMod.nat_cast_eq_zero.mpr
    simp [Nat.cast_mul]
    rw [Nat.cast_eq_zero]
    exact dvd_mul_right p a.val


-- All elements in ℤ₃ are multiplicatively unipotent.
theorem zmod_3_mul_unipotent (a : ZMod 3) : ∃ n : ℕ, n > 0 ∧ a ^ n = 1 := by
  cases a
  case zero =>
    use 1
    constructor
    · exact Nat.one_pos
    · simp
  case one =>
    use 1
    constructor
    · exact Nat.one_pos
    · simp
  case succ a' =>
    cases a'
    case zero =>
      use 2
      constructor
      · exact Nat.succ_pos 0
      · simp
    case succ a'' =>
      exfalso
      apply Nat.not_lt_zero (Nat.succ a'')

