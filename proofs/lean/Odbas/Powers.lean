import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Odbas.NearMisses
import Odbas.Part

/-! `a ^ b` and `a √ b` on ℚ, ℝ and ℂ. -/

namespace Odbas.Powers
open Partial

/-- When `a ^ b` is a real number: 0 has no negative powers, and a negative number only has those
that are repeated multiplications or divisions. -/
abbrev Defined (a b : ℝ) : Prop := 0 < a ∨ a = 0 ∧ 0 ≤ b ∨ a ≠ 0 ∧ ∃ n : ℤ, b = n

theorem defined_nat (m n : ℕ) : Defined m n := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exact .inr (.inl ⟨Nat.cast_zero, n.cast_nonneg⟩)
  · exact .inl (Nat.cast_pos.mpr h)

/-! ### Roots -/

/-- What is needed of a √ b, on ℝ or ℂ: b is a whole number. -/
structure Roots {K : Type} [Field K] (op : K → K → K → Prop) : Prop where
  whole {a b c : K} : op a b c → ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a
  value (m : ℕ) {n : ℕ} : n ≠ 0 → op ((m : K) ^ n) n m
  same {a b c d : K} : op a b c → op a b d → c = d

section
variable {K : Type} [Field K] [CharZero K] {op : K → K → K → Prop} (r : Roots op)
include r

theorem no (a c : K) : ¬ op a 0 c := fun h => by
  obtain ⟨n, n0, e, _⟩ := r.whole h; exact n0 (by exact_mod_cast e.symm)
theorem check {a b c : ℕ} (h : op a b c) : c ^ b = a := by
  obtain ⟨n, _, e, h⟩ := r.whole h
  obtain rfl : b = n := by exact_mod_cast e
  exact_mod_cast h
theorem at' {a b c : ℕ} (h : c ^ b = a) (b0 : b ≠ 0) : op a b c := by
  subst h; rw [Nat.cast_pow]; exact r.value c b0
/-- The root of a perfect power is the number that it is a power of. -/
theorem only {a b c : ℕ} (h : c ^ b = a) (b0 : b ≠ 0) {x : K} (k : op a b x) : x = c :=
  r.same k (at' r h b0)
/-- a √ a is only whole for 1. -/
theorem self {a x b c : K} (h : op a a x) (k : op b x c) : a = 1 ∧ x = 1 := by
  obtain ⟨n, n0, e, h'⟩ := r.whole h
  obtain ⟨m, _, rfl, _⟩ := r.whole k
  subst e
  have h' : m ^ n = n := by exact_mod_cast h'
  have n1 : n = 1 := by
    by_contra n1
    have : m ≠ 0 := fun c0 => n0 (by rw [← h', c0, Nat.zero_pow (Nat.pos_of_ne_zero n0)])
    have : m ≠ 1 := fun c1 => n1 (by rw [← h', c1, Nat.one_pow])
    have := Nat.pow_le_pow_left (show 2 ≤ m by omega) n
    have := @Nat.lt_two_pow_self n
    omega
  subst n1; rw [pow_one] at h'; subst h'
  exact ⟨Nat.cast_one, Nat.cast_one⟩

theorem not_closed : ¬ Closed op := Partial.not_closed (no r)
theorem wellDefined : WellDefined op := by
  rintro a b c d x y rfl rfl h k; exact r.same h k
theorem first (a : ℕ) : op a (1 : ℕ) a := at' r (pow_one a) one_ne_zero
theorem not_associative : ¬ Associative op := fun h => by
  have k : op (16 : ℕ) (2 : ℕ) (4 : ℕ) := at' r rfl two_ne_zero
  obtain ⟨x, h1, h2⟩ := (h (16 : ℕ) (4 : ℕ) (2 : ℕ) (4 : ℕ)).mpr
    ⟨(2 : ℕ), at' r rfl two_ne_zero, k⟩
  rw [only r (c := 2) rfl four_ne_zero h1] at h2
  exact absurd (check r h2) (by decide)
theorem not_flexible : ¬ Flexible op := fun h => by
  obtain ⟨x, h1, h2⟩ := (h (4 : ℕ) (1 : ℕ) (4 : ℕ)).mpr ⟨(1 : ℕ), at' r rfl four_ne_zero, first r 4⟩
  rw [only r (c := 4) rfl one_ne_zero h1] at h2
  exact absurd (check r h2) (by decide)
theorem not_commutative : ¬ Commutative op := fun h =>
  absurd (check r ((h (4 : ℕ) (1 : ℕ) (4 : ℕ)).mp (first r 4))) (by decide)
theorem not_unipotent : ¬ Unipotent op := fun h =>
  absurd (check r ((h (1 : ℕ) (2 : ℕ) (1 : ℕ)).mp (first r 1))) (by decide)
theorem not_leftZeropotent : ¬ LeftZeropotent op := fun h =>
  absurd (check r ((h (1 : ℕ) (2 : ℕ) (2 : ℕ)).mp ⟨(1 : ℕ), first r 1, first r 2⟩)) (by decide)
theorem not_rightZeropotent : ¬ RightZeropotent op := Partial.not_rightZeropotent (no r) (first r 1)
theorem not_leftUnar : ¬ LeftUnar op := Partial.not_leftUnar (no r) (first r 1)
theorem not_rightUnar : ¬ RightUnar op := fun h =>
  absurd (check r ((h (1 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ)).mp (first r 1))) (by decide)
theorem not_leftAutodistributive : ¬ LeftAutodistributive op := fun h => by
  obtain ⟨x, y, h1, h2, h3⟩ := (h (16 : ℕ) (1 : ℕ) (2 : ℕ) (16 : ℕ)).mp
    ⟨(1 : ℕ), at' r rfl two_ne_zero, first r 16⟩
  rw [only r (c := 16) rfl one_ne_zero h1, only r (c := 4) rfl two_ne_zero h2] at h3
  exact absurd (check r h3) (by decide)
theorem not_rightAutodistributive : ¬ RightAutodistributive op := fun h => by
  obtain ⟨x, h1, h2⟩ := (h (2 : ℕ) (16 : ℕ) (4 : ℕ) (2 : ℕ)).mpr
    ⟨(4 : ℕ), (2 : ℕ), at' r rfl two_ne_zero, at' r rfl two_ne_zero, at' r rfl two_ne_zero⟩
  rw [only r (c := 2) rfl four_ne_zero h1] at h2
  exact absurd (check r h2) (by decide)
theorem not_leftAlternative : ¬ LeftAlternative op := fun h => by
  obtain ⟨x, h1, h2⟩ := (h (16 : ℕ) (2 : ℕ) (2 : ℕ)).mpr
    ⟨(4 : ℕ), at' r rfl two_ne_zero, at' r rfl four_ne_zero⟩
  obtain ⟨n, _, e, rfl⟩ := r.whole h2
  obtain rfl : 2 = n := by exact_mod_cast e
  exact absurd (check r (c := 4) (by exact_mod_cast h1)) (by decide)
theorem not_rightAlternative : ¬ RightAlternative op := fun h => by
  obtain ⟨x, h1, h2⟩ := (h (2 : ℕ) (16 : ℕ) (2 : ℕ)).mp
    ⟨(4 : ℕ), at' r rfl two_ne_zero, at' r rfl two_ne_zero⟩
  exact absurd (self r h1 h2).1 (by exact_mod_cast (by decide : (2 : ℕ) ≠ 1))
theorem not_moufang : ¬ Moufang op := fun h => by
  obtain ⟨x, y, h1, h2, h3⟩ := (h (16 : ℕ) (1 : ℕ) (1 : ℕ) (16 : ℕ)).mp
    ⟨(16 : ℕ), (1 : ℕ), first r 16, at' r rfl (by decide), first r 16⟩
  rw [only r (c := 16) rfl one_ne_zero h1] at h2
  obtain ⟨n, _, e, rfl⟩ := r.whole h3
  obtain rfl : 1 = n := by exact_mod_cast e
  exact absurd (check r (c := 16) (by exact_mod_cast h2)) (by decide)
theorem not_leftSemimedial : ¬ LeftSemimedial op := fun h => by
  obtain ⟨x, y, h1, h2, h3⟩ := (h (16 : ℕ) (1 : ℕ) (2 : ℕ) (2 : ℕ)).mpr
    ⟨(16 : ℕ), (4 : ℕ), first r 16, at' r rfl two_ne_zero, at' r rfl four_ne_zero⟩
  rw [only r (c := 1) rfl two_ne_zero h2] at h3
  obtain ⟨n, _, e, rfl⟩ := r.whole h3
  obtain rfl : 1 = n := by exact_mod_cast e
  exact absurd (check r (c := 2) (by exact_mod_cast h1)) (by decide)
theorem not_rightSemimedial : ¬ RightSemimedial op := fun h => by
  obtain ⟨x, y, _, h2, h3⟩ := (h (2 : ℕ) (16 : ℕ) (1 : ℕ) (4 : ℕ)).mpr
    ⟨(4 : ℕ), (1 : ℕ), at' r rfl two_ne_zero, at' r rfl two_ne_zero, first r 4⟩
  exact absurd (self r h2 h3).1 (by exact_mod_cast (by decide : (2 : ℕ) ≠ 1))
theorem not_medial : ¬ Medial op := fun h => not_leftSemimedial r fun a b c v => h a a b c v
theorem jordanIdentity : JordanIdentity op := fun a b v => by
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := self r h2 h3
    have s (z : K) {w : K} (k : op z 1 w) : w = z := by
      obtain ⟨n, _, e, k⟩ := r.whole k
      obtain rfl : 1 = n := by exact_mod_cast e
      rwa [pow_one] at k
    obtain ⟨n, n0, rfl, _⟩ := r.whole h1
    have := s _ h3; subst this
    exact ⟨1, n, h2, by simpa using first r n, h1⟩
  · rintro ⟨x, y, h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := self r h1 h2
    obtain ⟨n, n0, e, k⟩ := r.whole h2
    obtain rfl : 1 = n := by exact_mod_cast e
    rw [pow_one] at k; subst k
    obtain ⟨n, n0, rfl, k⟩ := r.whole h3
    have v1 : v = 1 := r.same h3 (by simpa using r.value 1 n0)
    subst v1
    exact ⟨1, 1, h3, h1, h1⟩
theorem rightUnital (one : ∀ a, op a 1 a) : RightUnital op := ⟨1, one, fun e h => by
  obtain ⟨n, _, rfl, k⟩ := r.whole (h (2 : ℕ))
  have : (2 : ℕ) ^ n = 2 ^ 1 := by exact_mod_cast k
  rw [Nat.pow_right_injective (le_refl 2) this, Nat.cast_one]⟩
theorem rightCancellative : RightCancellative op := by
  rintro a b c x h k
  obtain ⟨n, _, rfl, h'⟩ := r.whole h
  obtain ⟨m, _, e, k'⟩ := r.whole k
  obtain rfl : n = m := by exact_mod_cast e
  exact h'.symm.trans k'
theorem not_leftCancellative : ¬ LeftCancellative op := fun h => by
  have := h (1 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) (first r 1) (at' r rfl two_ne_zero)
  exact absurd this (by exact_mod_cast (by decide : (1 : ℕ) ≠ 2))
theorem leftAbsorbant : WhereDefined.LeftAbsorbant op :=
  ⟨1, ⟨1, 1, by simpa using first r 1⟩, fun a v h => by
    obtain ⟨n, n0, rfl, _⟩ := r.whole h
    exact r.same h (by simpa using r.value 1 n0)⟩
theorem not_rightAbsorbant : ¬ RightAbsorbant op := fun ⟨z, h⟩ => by
  obtain ⟨n, n0, _, k⟩ := r.whole (h 0)
  rw [pow_eq_zero_iff n0] at k; subst k; exact no r _ _ (h 0)
theorem not_rightDivisible : ¬ RightDivisible op := fun h => by
  obtain ⟨y, h, _⟩ := h 0 1
  obtain ⟨n, _, _, k⟩ := r.whole h
  rw [one_pow] at k; exact one_ne_zero k
end

/-- 2 √ 2 is not a whole number, but it has a root of its own. -/
theorem not_powerAssociative {K : Type} [Field K] [CharZero K] {op : K → K → K → Prop}
    (r : Roots op) {x v : K} (h1 : op (2 : ℕ) (2 : ℕ) x) (h2 : op x (2 : ℕ) v) :
    ¬ PowerAssociative op := fun h => by
  obtain ⟨y, z, rfl, ⟨w, rfl, h3⟩, h4⟩ := (h (2 : ℕ) 0 1 v).mpr ⟨x, ⟨(2 : ℕ), rfl, h1⟩, h2⟩
  exact absurd (self r h3 h4).1 (by exact_mod_cast (by decide : (2 : ℕ) ≠ 1))

end Odbas.Powers
