import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.LeftRegular
import Odbas.Octonions
import Odbas.Radicable
import Odbas.RealSymmetries
import Odbas.Repeats
import Odbas.Symmetries

/-! (𝕆, /) -/

namespace binary.octonion.right_div
open Odbas

theorem closed :
    ¬ Partial.Closed (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_closed Hypercomplex.no

theorem closed_except :
    Partial.Except.Closed (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.over_closed

theorem unital :
    ¬ Partial.Unital (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.unital_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem left_unital :
    ¬ Partial.LeftUnital (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_leftUnital Hypercomplex.no

theorem right_unital :
    Partial.RightUnital (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.rightUnital

theorem inversible :
    ¬ Partial.Inversible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.inversible_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.leftInversible_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.rightInversible_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_weaklyInversible Hypercomplex.no

theorem weakly_inversible_except :
    Partial.Except.WeaklyInversible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.over_weaklyInversible one_ne_zero (fun _ => Hypercomplex.mul_inv)

theorem regular :
    ¬ Partial.Regular (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_regular Hypercomplex.no

theorem regular_except :
    Partial.Except.Regular (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.over_regular ExceptZero.ofOctonion

theorem uniquely_regular :
    ¬ Partial.UniquelyRegular (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_uniquelyRegular Hypercomplex.no

theorem uniquely_regular_except :
    Partial.Except.UniquelyRegular (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.over_uniquelyRegular ExceptZero.ofOctonion

theorem left_cancellative :
    ¬ Partial.LeftCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_leftCancellative

theorem left_cancellative_except :
    Partial.Except.LeftCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.over_leftCancellative ExceptZero.ofOctonion

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.rightCancellative Octonion.rightAlternative

theorem associative :
    ¬ Partial.Associative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_associative

theorem flexible :
    ¬ Partial.Flexible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_flexible

theorem commutative :
    ¬ Partial.Commutative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_commutative Hypercomplex.no (Hypercomplex.at_one 0)

theorem centerless :
    ¬ Partial.Centerless (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.centerless_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.anticommutative_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.leftAnticommutative_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.rightAnticommutative_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem absorbant :
    ¬ Partial.Absorbant (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_absorbant Hypercomplex.no

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_leftAbsorbant Hypercomplex.no

theorem left_absorbant_where_defined :
    Partial.WhereDefined.LeftAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  ExceptZero.over_leftAbsorbant one_ne_zero

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_rightAbsorbant

theorem idempotent :
    ¬ Partial.Idempotent (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_idempotent Hypercomplex.no

theorem conservative :
    ¬ Partial.Conservative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_conservative Hypercomplex.no

theorem unipotent :
    ¬ Partial.Unipotent (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_unipotent Hypercomplex.no (Hypercomplex.at_one 1)

theorem unipotent_where_defined :
    Partial.WhereDefined.Unipotent (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  ExceptZero.over_unipotent (fun _ => Hypercomplex.mul_inv)

theorem periodic :
    ¬ Partial.Periodic (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.periodic_of_no_neutral (Partial.no_neutral Hypercomplex.no)

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_leftZeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_rightZeropotent Hypercomplex.no (Hypercomplex.at_one 1)

theorem well_defined :
    Partial.WellDefined (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.wellDefined

theorem left_unar :
    ¬ Partial.LeftUnar (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_leftUnar Hypercomplex.no (Hypercomplex.at_one 1)

theorem right_unar :
    ¬ Partial.RightUnar (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_rightUnar

theorem left_zero :
    ¬ Partial.LeftZero (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_leftZero Hypercomplex.no

theorem right_zero :
    ¬ Partial.RightZero (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_rightZero Hypercomplex.no

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_leftAutodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_rightAutodistributive

theorem power_associative :
    ¬ Partial.PowerAssociative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_powerAssociative

theorem moufang :
    ¬ Partial.Moufang (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_moufang

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_leftAlternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_rightAlternative

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Octonion.not_leftSemimedial_div

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Octonion.not_rightSemimedial_div

theorem medial :
    ¬ Partial.Medial (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  fun h => left_semimedial fun a b c v => h a a b c v

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.div_jordanIdentity

theorem central :
    ¬ Partial.Central (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_central Hypercomplex.no

theorem left_divisible :
    ¬ Partial.LeftDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_leftDivisible Hypercomplex.no

theorem left_divisible_except :
    Partial.Except.LeftDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.over_leftDivisible ExceptZero.ofOctonion

theorem right_divisible :
    ¬ Partial.RightDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Hypercomplex.not_rightDivisible

theorem right_divisible_except :
    Partial.Except.RightDivisible (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) 0 :=
  ExceptZero.over_rightDivisible ExceptZero.ofOctonion

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_closed closed

theorem torsion_free :
    ¬ Partial.TorsionFree (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => absurd rfl h.1) one_ne_zero

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent :
    ¬ Partial.Nilpotent (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable :
    ¬ Partial.Solvable (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_solvable_of closed

theorem simple :
    ¬ Partial.Simple (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Partial.not_simple_of closed

theorem left_regular :
    ¬ Partial.LeftRegular (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable :
    ¬ Partial.Radicable (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Radicable.Parts.not_square (a := 0) fun x ⟨b, e⟩ => by rw [Hypercomplex.div_self b] at e; exact one_ne_zero e

theorem rigid :
    ¬ Partial.Rigid (fun a b c => b ≠ 0 ∧ a / b = c : Odbas.Octonion → Odbas.Octonion → Odbas.Octonion → Prop) :=
  Symmetries.pairs_right

end binary.octonion.right_div
