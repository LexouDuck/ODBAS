import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Roots
import Odbas.Symmetries

/-! (ℕ, √) -/

namespace binary.nat.root
open Odbas

private theorem self (a c : Nat) (h : (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) a a c) : a = 1 := by
  obtain ⟨a0, h⟩ := h
  by_contra a1
  have : c ≠ 0 := fun c0 => a0 (by rw [← h, c0, Nat.zero_pow (Nat.pos_of_ne_zero a0)])
  have : c ≠ 1 := fun c1 => a1 (by rw [← h, c1, Nat.one_pow])
  have := Nat.pow_le_pow_left (show 2 ≤ c by omega) a
  have := @Nat.lt_two_pow_self a
  omega
private theorem square (c : Nat) : c ^ 2 ≠ 2 ∧ (c ^ 2 = 4 → c = 2) := by
  rcases Nat.lt_or_ge c 3 with h | h
  · interval_cases c <;> simp
  · constructor <;> intros <;> nlinarith
private theorem small : Roots.Small (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) where
  distinct := by decide
  no _ _ h := h.1 rfl
  first a c := by simp
  zero b c h := by simpa [h.1] using h.2
  one b c h := (Nat.pow_eq_one.mp h.2).resolve_right h.1
  zero_two c := by simp
  one_two c := by simp
  two_two c h := (square c).1 h.2
  four_two c := ⟨fun h => (square c).2 h.2, fun h => by rw [h]; decide⟩
  four_four c h := absurd (self 4 c h) (by decide)

theorem closed : ¬ Partial.Closed (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_closed small.no

theorem unital : ¬ Partial.Unital (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral small.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_leftUnital small.no

theorem right_unital :
    Partial.RightUnital (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  ⟨1, fun a => ⟨by decide, Nat.pow_one a⟩, fun e h =>
    Nat.pow_right_injective (Nat.le_refl 2) ((h 2).2.trans (Nat.pow_one 2).symm)⟩

theorem inversible :
    ¬ Partial.Inversible (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral small.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral small.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral small.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_weaklyInversible small.no

theorem regular : ¬ Partial.Regular (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_regular small.no

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_uniquelyRegular small.no

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_leftCancellative small

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) := by
  rintro a b c x ⟨_, h⟩ ⟨_, g⟩; exact h.symm.trans g

theorem associative :
    ¬ Partial.Associative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_associative small

theorem flexible : ¬ Partial.Flexible (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_flexible small

theorem commutative :
    ¬ Partial.Commutative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_commutative small.no ((small.first 0 0).mpr rfl)

theorem centerless : ¬ Partial.Centerless (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral small.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral small.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_absorbant small.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_leftAbsorbant small.no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.leftAbsorbant small

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_rightAbsorbant small

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_idempotent small.no

theorem idempotent_where_defined :
    Partial.WhereDefined.Idempotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.idempotent small self

theorem conservative :
    ¬ Partial.Conservative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_conservative small.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_unipotent small.no ((small.first 1 1).mpr rfl)

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.unipotent small self

theorem periodic : ¬ Partial.Periodic (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral small.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_leftZeropotent small

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_rightZeropotent small.no ((small.first 1 1).mpr rfl)

theorem right_zeropotent_where_defined :
    Partial.WhereDefined.RightZeropotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.rightZeropotent small self

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) := by
  rintro a b c d x y rfl rfl ⟨b0, h⟩ ⟨_, g⟩; exact Nat.pow_left_injective b0 (h.trans g.symm)

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_leftUnar small.no ((small.first 1 1).mpr rfl)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_rightUnar small

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_leftZero small.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_rightZero small.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_leftAutodistributive small

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_rightAutodistributive small

theorem power_associative :
    Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.powerAssociative small.first self

theorem moufang : ¬ Partial.Moufang (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_moufang small

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_leftAlternative small

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_rightAlternative small

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_leftSemimedial small

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_rightSemimedial small

theorem medial : ¬ Partial.Medial (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_medial small

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.jordanIdentity small.first self

theorem central : ¬ Partial.Central (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_central small.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_leftDivisible small.no

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Roots.not_rightDivisible small

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable : ¬ Partial.Radicable (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  Radicable.Parts.not_root (a := 2) fun x ⟨_, h⟩ => ⟨x, h⟩

private theorem times {f g : ℕ → ℕ} (b : ∀ a, g (f a) = a) (k : ∀ a, f (g a) = a) (h : ∀ a b, f (a ^ b) = f a ^ f b) (n : ℕ) : f n = n := by
  -- a number x that becomes 2
  have two : 1 < f (g 2) := by rw [k]; decide
  have mul (m n : ℕ) : f (m * n) = f m * f n := by
    have := h (g 2) (m * n)
    rw [pow_mul, h, h, ← pow_mul] at this
    exact (Nat.pow_right_injective two this).symm
  have pow (m n : ℕ) : f (m ^ n) = f m ^ n := by
    induction n with
    | zero =>
      have := mul 1 1; rw [Nat.mul_one] at this
      have p : f 1 ≠ 0 := fun z => by
        have := mul 1 (g 2); rw [Nat.one_mul, z, Nat.zero_mul, k] at this; exact absurd this (by decide)
      rw [Nat.pow_zero, Nat.pow_zero]; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero p) (by omega)
    | succ n ih => rw [Nat.pow_succ, mul, ih, Nat.pow_succ]
  have := h (g 2) n
  rw [pow] at this
  exact (Nat.pow_right_injective two this).symm

theorem rigid : Partial.Rigid (fun a b c => b ≠ 0 ∧ c ^ b = a : Nat → Nat → Nat → Prop) :=
  fun f g b k h => by
  have up {c n : ℕ} (n0 : n ≠ 0) : f n ≠ 0 ∧ f c ^ f n = f (c ^ n) := (h _ _ _).mp ⟨n0, rfl⟩
  have zero : f 0 = 0 := by by_contra z; exact (up (c := 0) (n := g 0) fun e => z (by have := k 0; rwa [e] at this)).1 (k 0)
  have one : f 1 = 1 := by
    have := (up (c := g 2) (n := 1) one_ne_zero).2
    rw [pow_one, k] at this; exact Nat.pow_right_injective (le_refl 2) (this.trans (pow_one 2).symm)
  refine times b k fun a n => ?_
  by_cases n0 : n = 0
  · rw [n0, zero, pow_zero, pow_zero, one]
  · exact (up n0).2.symm

end binary.nat.root
