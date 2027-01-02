import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.PartialAverages
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (ℤ, mean) -/

namespace binary.int.mean
open Odbas

private theorem halfway : PartialAverages.Halfway (fun a b c => a + b = 2 * c : Int → Int → Int → Prop)
    (id : Int → ℤ) (fun k => (k : ℤ)) :=
  ⟨id, fun _ _ _ => Iff.rfl, fun _ => rfl⟩

theorem well_defined : Partial.WellDefined (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.wellDefined

theorem closed : ¬ Partial.Closed (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_closed

theorem unital : ¬ Partial.Unital (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.unital_of_no_neutral halfway.no_neutral

theorem left_unital : ¬ Partial.LeftUnital (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftUnital

theorem right_unital :
    ¬ Partial.RightUnital (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightUnital

theorem inversible : ¬ Partial.Inversible (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.inversible_of_no_neutral halfway.no_neutral

theorem left_inversible :
    ¬ Partial.LeftInversible (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.leftInversible_of_no_neutral halfway.no_neutral

theorem right_inversible :
    ¬ Partial.RightInversible (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.rightInversible_of_no_neutral halfway.no_neutral

theorem weakly_inversible :
    ¬ Partial.WeaklyInversible (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_weaklyInversible

theorem regular : Partial.Regular (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.regular

theorem uniquely_regular :
    Partial.UniquelyRegular (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.uniquelyRegular

theorem left_cancellative :
    Partial.LeftCancellative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.leftCancellative

theorem right_cancellative :
    Partial.RightCancellative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.rightCancellative

theorem associative :
    ¬ Partial.Associative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_associative

theorem flexible : Partial.Flexible (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.flexible

theorem commutative : Partial.Commutative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.commutative

theorem centerless : ¬ Partial.Centerless (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.centerless_of_no_neutral halfway.no_neutral

theorem anticommutative :
    ¬ Partial.Anticommutative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.anticommutative_of_no_neutral halfway.no_neutral

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.leftAnticommutative_of_no_neutral halfway.no_neutral

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.rightAnticommutative_of_no_neutral halfway.no_neutral

theorem absorbant : ¬ Partial.Absorbant (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_absorbant

theorem left_absorbant :
    ¬ Partial.LeftAbsorbant (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftAbsorbant

theorem right_absorbant :
    ¬ Partial.RightAbsorbant (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightAbsorbant

theorem idempotent : Partial.Idempotent (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.idempotent

theorem conservative :
    ¬ Partial.Conservative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_conservative

theorem unipotent : ¬ Partial.Unipotent (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_unipotent

theorem periodic : ¬ Partial.Periodic (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.periodic_of_no_neutral halfway.no_neutral

theorem left_zeropotent :
    ¬ Partial.LeftZeropotent (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftZeropotent

theorem right_zeropotent :
    ¬ Partial.RightZeropotent (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightZeropotent

theorem left_unar : ¬ Partial.LeftUnar (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftUnar

theorem right_unar : ¬ Partial.RightUnar (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightUnar

theorem left_zero : ¬ Partial.LeftZero (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftZero

theorem right_zero : ¬ Partial.RightZero (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightZero

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftAutodistributive

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightAutodistributive

theorem moufang : ¬ Partial.Moufang (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_moufang

theorem left_alternative :
    ¬ Partial.LeftAlternative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftAlternative

theorem right_alternative :
    ¬ Partial.RightAlternative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightAlternative

theorem power_associative :
    Partial.PowerAssociative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.powerAssociative

theorem left_semimedial :
    ¬ Partial.LeftSemimedial (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_leftSemimedial

theorem right_semimedial :
    ¬ Partial.RightSemimedial (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_rightSemimedial

theorem medial : ¬ Partial.Medial (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_medial

theorem jordan_identity :
    Partial.JordanIdentity (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.jordanIdentity

theorem central : ¬ Partial.Central (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.not_central

theorem left_divisible :
    Partial.LeftDivisible (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.leftDivisible (fun x => ⟨x, rfl⟩)

theorem right_divisible :
    Partial.RightDivisible (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  halfway.rightDivisible (fun x => ⟨x, rfl⟩)

theorem left_involutory :
    ¬ Partial.LeftInvolutory (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Repeats.not_closed closed

theorem torsion_free : ¬ Partial.TorsionFree (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Repeats.not_unital well_defined unital

theorem diassociative :
    ¬ Partial.Diassociative (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Repeats.not_left_alternative left_alternative

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Repeats.not_complete_of (z := 0) (b := 1) (fun _ h => by omega) (by decide)

theorem semisymmetric :
    ¬ Partial.Semisymmetric (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property :
    ¬ Partial.InverseProperty (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Partial.not_simple_of closed

theorem left_regular : ¬ Partial.LeftRegular (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  LeftRegular.not_of well_defined (a := 0) (b := 2) (v := 1) (by norm_num) (by norm_num)

theorem radicable : Partial.Radicable (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Radicable.Parts.of_idempotent idempotent

theorem rigid : ¬ Partial.Rigid (fun a b c => a + b = 2 * c : Int → Int → Int → Prop) :=
  Symmetries.not_rigid_part (-·) Int.neg_neg (fun a b v h => by omega) (a := 1) (by decide)

end binary.int.mean
