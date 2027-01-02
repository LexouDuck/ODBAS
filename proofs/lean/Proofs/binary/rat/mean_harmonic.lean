import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.PartialAverages
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℚ, mean_H) -/

namespace binary.rat.mean_harmonic
open Odbas Odbas.PartialAverages

theorem well_defined :
    Partial.WellDefined (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_wellDefined

theorem closed :
    ¬ Partial.Closed (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_closed

theorem unital :
    ¬ Partial.Unital (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.unital_of_no_neutral no_harmonic_neutral

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftUnital

theorem right_unital :
    ¬ Partial.RightUnital (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightUnital

theorem inversible :
    ¬ Partial.Inversible (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.inversible_of_no_neutral no_harmonic_neutral

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftInversible_of_no_neutral no_harmonic_neutral

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightInversible_of_no_neutral no_harmonic_neutral

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_weaklyInversible

theorem regular :
    ¬ Partial.Regular (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_regular

theorem regular_except :
    Partial.Except.Regular (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) 0 :=
  harmonic_regular_except

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_uniquelyRegular

theorem uniquely_regular_except :
    Partial.Except.UniquelyRegular (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) 0 :=
  harmonic_uniquelyRegular_except

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftCancellative

theorem left_cancellative_except :
    Partial.Except.LeftCancellative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) 0 :=
  harmonic_leftCancellative_except

theorem right_cancellative :
    ¬ Partial.RightCancellative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightCancellative

theorem right_cancellative_except :
    Partial.Except.RightCancellative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) 0 :=
  harmonic_rightCancellative_except

theorem associative :
    ¬ Partial.Associative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_associative

theorem flexible :
    Partial.Flexible (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_flexible

theorem commutative :
    Partial.Commutative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_commutative

theorem centerless :
    ¬ Partial.Centerless (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.centerless_of_no_neutral no_harmonic_neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.anticommutative_of_no_neutral no_harmonic_neutral

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.leftAnticommutative_of_no_neutral no_harmonic_neutral

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.rightAnticommutative_of_no_neutral no_harmonic_neutral

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_absorbant

theorem absorbant_where_defined :
    Partial.WhereDefined.Absorbant (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_absorbant_where_defined

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftAbsorbant

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_leftAbsorbant_where_defined

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightAbsorbant

theorem right_absorbant_where_defined :
    Partial.WhereDefined.RightAbsorbant (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_rightAbsorbant_where_defined

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_idempotent

theorem idempotent_where_defined :
    Partial.WhereDefined.Idempotent (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_idempotent_where_defined

theorem conservative :
    ¬ Partial.Conservative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_conservative

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_unipotent

theorem periodic :
    ¬ Partial.Periodic (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.periodic_of_no_neutral no_harmonic_neutral

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftZeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightZeropotent

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftUnar

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightUnar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftZero

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightZero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftAutodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightAutodistributive

theorem moufang :
    ¬ Partial.Moufang (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_moufang

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftAlternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightAlternative

theorem power_associative :
    Partial.PowerAssociative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_powerAssociative

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftSemimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightSemimedial

theorem medial :
    ¬ Partial.Medial (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_medial

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  harmonic_jordanIdentity

theorem central :
    ¬ Partial.Central (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_central

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_leftDivisible

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  not_harmonic_rightDivisible

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_left_alternative left_alternative

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd (add_zero 0) h.1) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  LeftRegular.not_of well_defined (a := 1) (b := 3) (v := (3 / 2)) (by norm_num) (by norm_num)

theorem radicable :
    ¬ Partial.Radicable (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨b, e⟩ => b (by
    have : 2 * x * x = 0 := by rwa [div_eq_zero_iff, or_iff_left b] at e
    have : x = 0 := by simpa using this
    rw [this, add_zero])

theorem rigid :
    ¬ Partial.Rigid (fun a b c => a + b ≠ 0 ∧ 2 * a * b / (a + b) = c : ℚ → ℚ → ℚ → Prop) :=
  Symmetries.not_rigid_part (-·) neg_neg (fun a b v ⟨n, e⟩ => ⟨by rw [← neg_add]; exact neg_ne_zero.mpr n, by
    rw [← e, ← neg_add, div_neg, mul_neg, mul_neg, neg_mul, neg_neg]⟩) (a := 1) (by norm_num)

end binary.rat.mean_harmonic
