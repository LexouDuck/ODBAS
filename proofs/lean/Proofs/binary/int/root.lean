import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Roots

/-! (ℤ, √) -/

namespace binary.int.root
open Odbas

private theorem natural (c n : Nat) (n0 : n ≠ 0) (h : c ^ n = n) : n = 1 := by
  by_contra a1
  have : c ≠ 0 := fun c0 => n0 (by rw [← h, c0, Nat.zero_pow (Nat.pos_of_ne_zero n0)])
  have : c ≠ 1 := fun c1 => a1 (by rw [← h, c1, Nat.one_pow])
  have := Nat.pow_le_pow_left (show 2 ≤ c by omega) n
  have := @Nat.lt_two_pow_self n
  omega
private theorem self (a c : Int) (h : (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) a a c) : a = 1 := by
  obtain ⟨a0, h, _⟩ := h
  have := natural c.natAbs a.toNat (by omega) (by rw [← Int.natAbs_pow, h]; omega)
  omega
private theorem square (c : Int) : c ^ 2 ≠ 2 ∧ (c ^ 2 = 4 → 0 ≤ c → c = 2) := by
  constructor
  · intro h
    have : -2 < c := by nlinarith
    have : c < 2 := by nlinarith
    interval_cases c <;> simp at h
  · intro h c0; nlinarith
private theorem small : Roots.Small (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) where
  distinct := by decide
  no _ _ h := absurd h.1 (by decide)
  first a c := by simp
  zero b c h := by
    have := h.1; exact (pow_eq_zero_iff (by omega)).mp h.2.1
  one b c h := by
    obtain ⟨b0, h, hc⟩ := h
    have n0 : b.toNat ≠ 0 := by omega
    rcases Nat.even_or_odd b.toNat with even | odd
    · have : ¬ b % 2 = 1 := by have := Nat.even_iff.mp even; omega
      exact (pow_eq_one_iff_of_nonneg (hc.resolve_right this) n0).mp h
    · exact odd.strictMono_pow.injective (h.trans (one_pow _).symm)
  zero_two c := by simp +contextual
  one_two c := by
    constructor
    · rintro ⟨_, h, hc⟩
      have h : c ^ 2 = 1 := h
      have := hc.resolve_right (by decide)
      nlinarith
    · rintro rfl; decide
  two_two c h := (square c).1 h.2.1
  four_two c := ⟨fun h => (square c).2 h.2.1 (h.2.2.resolve_right (by decide)), fun h => by rw [h]; decide⟩
  four_four c h := absurd (self 4 c h) (by decide)

theorem closed :
    ¬ Partial.Closed (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_closed small.no

theorem unital :
    ¬ Partial.Unital (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral small.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_leftUnital small.no

theorem right_unital :
    Partial.RightUnital (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  ⟨1, fun a => ⟨by decide, pow_one a, .inr rfl⟩, fun e h => by
    have ⟨e0, g, _⟩ := h 2
    have : (2 : ℕ) ^ e.toNat = 2 ^ 1 := by exact_mod_cast g
    have := Nat.pow_right_injective (le_refl 2) this
    omega⟩

theorem inversible :
    ¬ Partial.Inversible (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral small.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral small.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral small.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_weaklyInversible small.no

theorem regular :
    ¬ Partial.Regular (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_regular small.no

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_uniquelyRegular small.no

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_leftCancellative small

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  by
  rintro a b c x ⟨_, h, _⟩ ⟨_, g, _⟩; exact h.symm.trans g

theorem associative :
    ¬ Partial.Associative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_associative small

theorem flexible :
    ¬ Partial.Flexible (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_flexible small

theorem commutative :
    ¬ Partial.Commutative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_commutative small.no ((small.first 0 0).mpr rfl)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral small.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_absorbant small.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_leftAbsorbant small.no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.leftAbsorbant small

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_rightAbsorbant small

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_idempotent small.no

theorem idempotent_where_defined :
    Partial.WhereDefined.Idempotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.idempotent small self

theorem conservative :
    ¬ Partial.Conservative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_conservative small.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_unipotent small.no ((small.first 1 1).mpr rfl)

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.unipotent small self

theorem periodic :
    ¬ Partial.Periodic (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral small.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_leftZeropotent small

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_rightZeropotent small.no ((small.first 1 1).mpr rfl)

theorem right_zeropotent_where_defined :
    Partial.WhereDefined.RightZeropotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.rightZeropotent small self

theorem well_defined :
    Partial.WellDefined (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  by
  rintro a b c d x y rfl rfl ⟨b0, h, hx⟩ ⟨_, g, hy⟩
  have n0 : b.toNat ≠ 0 := by omega
  have e := h.trans g.symm
  rcases Nat.even_or_odd b.toNat with even | odd
  · have : ¬ b % 2 = 1 := by have := Nat.even_iff.mp even; omega
    exact (pow_left_inj₀ (hx.resolve_right this) (hy.resolve_right this) n0).mp e
  · exact odd.strictMono_pow.injective e

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_leftUnar small.no ((small.first 1 1).mpr rfl)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_rightUnar small

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_leftZero small.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_rightZero small.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_leftAutodistributive small

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_rightAutodistributive small

theorem power_associative :
    Partial.PowerAssociative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.powerAssociative small.first self

theorem moufang :
    ¬ Partial.Moufang (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_moufang small

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_leftAlternative small

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_rightAlternative small

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_leftSemimedial small

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_rightSemimedial small

theorem medial :
    ¬ Partial.Medial (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_medial small

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.jordanIdentity small.first self

theorem central :
    ¬ Partial.Central (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_central small.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_leftDivisible small.no

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Roots.not_rightDivisible small

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd h.1 (lt_irrefl _)) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => 0 < b ∧ c ^ b.toNat = a ∧ (0 ≤ c ∨ b % 2 = 1) : Int → Int → Int → Prop) :=
  Radicable.Parts.not_root (a := 2) fun x ⟨p, h, _⟩ => by
    have : ((2 ^ x.toNat : ℕ) : ℤ) = (x.toNat : ℤ) := by push_cast; rw [h]; omega
    exact ⟨x.toNat, by exact_mod_cast this⟩

end binary.int.root
