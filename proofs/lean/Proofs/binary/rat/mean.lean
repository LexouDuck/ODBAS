import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.Symmetries

/-! (ℚ, mean) -/

namespace binary.rat.mean
open Odbas

private theorem halfway : Averages.Mean (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ)
    (id : ℚ → ℚ) 0 1 := ⟨id, fun _ _ => rfl, zero_ne_one⟩

theorem well_defined : Binary.WellDefined (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.wellDefined

theorem closed : Binary.Closed (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) := Averages.closed

theorem unital : ¬ Binary.Unital (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) := halfway.not_unital

theorem left_unital : ¬ Binary.LeftUnital (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightUnital

theorem inversible : ¬ Binary.Inversible (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_inversible

theorem left_inversible : ¬ Binary.LeftInversible (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightInversible

theorem weakly_inversible : ¬ Binary.WeaklyInversible (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_weaklyInversible

theorem regular : Binary.Regular (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.regular halfway.average

theorem uniquely_regular : Binary.UniquelyRegular (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.uniquelyRegular

theorem left_cancellative : Binary.LeftCancellative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.leftCancellative

theorem right_cancellative : Binary.RightCancellative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.rightCancellative

theorem associative : ¬ Binary.Associative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_associative

theorem flexible : Binary.Flexible (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.flexible halfway.average

theorem commutative : Binary.Commutative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.commutative halfway.average

theorem centerless : ¬ Binary.Centerless (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_centerless

theorem anticommutative : ¬ Binary.Anticommutative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_anticommutative

theorem left_anticommutative : ¬ Binary.LeftAnticommutative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Binary.RightAnticommutative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_absorbant

theorem left_absorbant : ¬ Binary.LeftAbsorbant (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_leftAbsorbant

theorem right_absorbant : ¬ Binary.RightAbsorbant (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightAbsorbant

theorem idempotent : Binary.Idempotent (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.idempotent halfway.average

theorem conservative : ¬ Binary.Conservative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_conservative

theorem unipotent : ¬ Binary.Unipotent (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_unipotent

theorem periodic : ¬ Binary.Periodic (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) := halfway.not_periodic

theorem left_zeropotent : ¬ Binary.LeftZeropotent (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) := halfway.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) := halfway.not_leftZero

theorem right_zero : ¬ Binary.RightZero (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightZero

theorem left_autodistributive : Binary.LeftAutodistributive (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.leftAutodistributive halfway.average

theorem right_autodistributive :
    Binary.RightAutodistributive (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.rightAutodistributive halfway.average

theorem moufang : ¬ Binary.Moufang (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) := halfway.not_moufang

theorem left_alternative : ¬ Binary.LeftAlternative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_leftAlternative

theorem right_alternative : ¬ Binary.RightAlternative (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.not_rightAlternative

theorem left_semimedial : Binary.LeftSemimedial (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.leftSemimedial halfway.average

theorem right_semimedial : Binary.RightSemimedial (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.rightSemimedial halfway.average

theorem medial : Binary.Medial (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.medial halfway.average

theorem jordan_identity : Binary.JordanIdentity (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Averages.jordanIdentity halfway.average

theorem central : ¬ Binary.Central (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) := halfway.not_central

theorem left_divisible : Binary.LeftDivisible (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.leftDivisible fun x => ⟨x, rfl⟩

theorem right_divisible : Binary.RightDivisible (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  halfway.rightDivisible fun x => ⟨x, rfl⟩

theorem left_involutory : ¬ Binary.LeftInvolutory (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  fun h => by have := h 0 1; norm_num at this

theorem rigid : ¬ Binary.Rigid (fun a b => (a + b) / 2 : ℚ → ℚ → ℚ) :=
  Symmetries.not_rigid (-·) neg_neg (fun a b => by ring) (a := 1) (by norm_num)

end binary.rat.mean
