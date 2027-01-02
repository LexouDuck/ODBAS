import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Roots

/-! (ℚ, √) -/

namespace binary.rat.root
open Odbas

private theorem injective {n : ℕ} (n0 : n ≠ 0) {x y : ℚ} (e : x ^ n = y ^ n) (hx : 0 ≤ x ∨ n % 2 = 1)
    (hy : 0 ≤ y ∨ n % 2 = 1) : x = y := by
  rcases Nat.even_or_odd n with even | odd
  · have : ¬ n % 2 = 1 := by have := Nat.even_iff.mp even; omega
    exact (pow_left_inj₀ (hx.resolve_right this) (hy.resolve_right this) n0).mp e
  · exact odd.strictMono_pow.injective e
/-- The root of a whole number is whole, or not rational. -/
private theorem whole {n : ℕ} (n0 : n ≠ 0) {k : ℤ} {c : ℚ} (h : c ^ n = k) :
    ∃ m : ℤ, c = m ∧ m ^ n = k := by
  have d : c.den ^ n = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  have e : c = c.num := (Rat.den_eq_one_iff c).mp ((Nat.pow_eq_one.mp d).resolve_right n0) |>.symm
  exact ⟨c.num, e, by rw [e] at h; exact_mod_cast h⟩
private theorem natural (c n : Nat) (n0 : n ≠ 0) (h : c ^ n = n) : n = 1 := by
  by_contra a1
  have : c ≠ 0 := fun c0 => n0 (by rw [← h, c0, Nat.zero_pow (Nat.pos_of_ne_zero n0)])
  have : c ≠ 1 := fun c1 => a1 (by rw [← h, c1, Nat.one_pow])
  have := Nat.pow_le_pow_left (show 2 ≤ c by omega) n
  have := @Nat.lt_two_pow_self n
  omega
private theorem self (a c : ℚ) (h : (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) a a c) : a = 1 := by
  obtain ⟨n, n0, rfl, h, _⟩ := h
  obtain ⟨m, rfl, g⟩ := whole n0 (k := n) (by exact_mod_cast h)
  rw [natural m.natAbs n n0 (by rw [← Int.natAbs_pow, g, Int.natAbs_natCast]), Nat.cast_one]
private theorem root {a d : ℚ} {n : ℕ} (n0 : n ≠ 0) (h : d ^ n = a) (d0 : 0 ≤ d) (c : ℚ) :
    (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) a n c ↔ c = d := by
  constructor
  · rintro ⟨k, _, e, g, hc⟩
    obtain rfl : n = k := by exact_mod_cast e
    exact injective n0 (g.trans h.symm) hc (.inl d0)
  · rintro rfl; exact ⟨n, n0, rfl, h, .inl d0⟩
private theorem small : Roots.Small (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) where
  distinct := by norm_num
  no a c h := by obtain ⟨n, n0, e, _⟩ := h; exact n0 (by exact_mod_cast e.symm)
  first a c := by
    constructor
    · rintro ⟨n, _, e, g, _⟩
      obtain rfl : 1 = n := by exact_mod_cast e
      rwa [pow_one] at g
    · rintro rfl; exact ⟨1, one_ne_zero, by simp, pow_one _, .inr rfl⟩
  zero b c h := by obtain ⟨n, n0, _, g, _⟩ := h; exact (pow_eq_zero_iff n0).mp g
  one b c h := by
    obtain ⟨n, n0, rfl, g, hc⟩ := h
    exact injective n0 (g.trans (one_pow n).symm) hc (.inl zero_le_one)
  zero_two c := by have := root (n := 2) (by decide) (zero_pow two_ne_zero) le_rfl c; rwa [Nat.cast_ofNat] at this
  one_two c := by have := root (n := 2) (by decide) (one_pow 2) zero_le_one c; rwa [Nat.cast_ofNat] at this
  two_two c h := by
    obtain ⟨n, n0, e, g, _⟩ := h
    obtain rfl : 2 = n := by exact_mod_cast e
    obtain ⟨m, _, g⟩ := whole n0 (k := 2) (by exact_mod_cast g)
    have : -2 < m := by nlinarith
    have : m < 2 := by nlinarith
    interval_cases m <;> simp at g
  four_two c := by
    have := root (a := 4) (n := 2) (by decide) (by norm_num) zero_le_two c; rwa [Nat.cast_ofNat] at this
  four_four c h := absurd (self 4 c h) (by norm_num)

theorem closed :
    ¬ Partial.Closed (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_closed small.no

theorem unital :
    ¬ Partial.Unital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral small.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftUnital small.no

theorem right_unital :
    Partial.RightUnital (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  ⟨1, fun a => (small.first a a).mpr rfl, fun e h => by
    obtain ⟨n, _, rfl, g, _⟩ := h 2
    have : (2 : ℕ) ^ n = 2 ^ 1 := by exact_mod_cast g
    rw [Nat.pow_right_injective (le_refl 2) this, Nat.cast_one]⟩

theorem inversible :
    ¬ Partial.Inversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral small.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral small.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral small.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_weaklyInversible small.no

theorem regular :
    ¬ Partial.Regular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_regular small.no

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_uniquelyRegular small.no

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_leftCancellative small

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  by
  rintro a b c x ⟨n, _, rfl, h, _⟩ ⟨k, _, e, g, _⟩
  obtain rfl : n = k := by exact_mod_cast e
  exact h.symm.trans g

theorem associative :
    ¬ Partial.Associative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_associative small

theorem flexible :
    ¬ Partial.Flexible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_flexible small

theorem commutative :
    ¬ Partial.Commutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_commutative small.no ((small.first 0 0).mpr rfl)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral small.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_absorbant small.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftAbsorbant small.no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.leftAbsorbant small

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_rightAbsorbant small

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_idempotent small.no

theorem idempotent_where_defined :
    Partial.WhereDefined.Idempotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.idempotent small self

theorem conservative :
    ¬ Partial.Conservative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_conservative small.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_unipotent small.no ((small.first 1 1).mpr rfl)

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.unipotent small self

theorem periodic :
    ¬ Partial.Periodic (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral small.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_leftZeropotent small

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_rightZeropotent small.no ((small.first 1 1).mpr rfl)

theorem right_zeropotent_where_defined :
    Partial.WhereDefined.RightZeropotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.rightZeropotent small self

theorem well_defined :
    Partial.WellDefined (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨n, n0, rfl, h, hx⟩ ⟨k, _, e, g, hy⟩
  obtain rfl : n = k := by exact_mod_cast e
  exact injective n0 (h.trans g.symm) hx hy

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftUnar small.no ((small.first 1 1).mpr rfl)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_rightUnar small

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftZero small.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_rightZero small.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_leftAutodistributive small

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_rightAutodistributive small

theorem power_associative :
    Partial.PowerAssociative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.powerAssociative small.first self

theorem moufang :
    ¬ Partial.Moufang (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_moufang small

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_leftAlternative small

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_rightAlternative small

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_leftSemimedial small

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_rightSemimedial small

theorem medial :
    ¬ Partial.Medial (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_medial small

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.jordanIdentity small.first self

theorem central :
    ¬ Partial.Central (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_central small.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_leftDivisible small.no

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Roots.not_rightDivisible small

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun v ⟨n, n0, e, _⟩ => absurd (by exact_mod_cast e.symm) n0) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => ∃ n : ℕ, n ≠ 0 ∧ b = n ∧ c ^ n = a ∧ (0 ≤ c ∨ n % 2 = 1) : ℚ → ℚ → ℚ → Prop) :=
  Radicable.Parts.not_root (a := 2) fun x ⟨n, _, e, h, _⟩ => ⟨n, by rw [e] at h; exact_mod_cast h⟩

end binary.rat.root
