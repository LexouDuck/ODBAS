import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.SymmetricInterval
import Odbas.Symmetries

/-! ([-1;1], mean) -/

namespace binary.interval_11.mean
open Odbas Odbas.SymmetricInterval

private theorem halfway : Averages.Mean Odbas.SymmetricInterval.mean
    Subtype.val zero one := mean_mean

theorem well_defined : Binary.WellDefined Odbas.SymmetricInterval.mean := Averages.wellDefined

theorem closed : Binary.Closed Odbas.SymmetricInterval.mean := Averages.closed

theorem unital : ¬ Binary.Unital Odbas.SymmetricInterval.mean := halfway.not_unital

theorem left_unital : ¬ Binary.LeftUnital Odbas.SymmetricInterval.mean := halfway.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital Odbas.SymmetricInterval.mean :=
  halfway.not_rightUnital

theorem inversible : ¬ Binary.Inversible Odbas.SymmetricInterval.mean := halfway.not_inversible

theorem left_inversible : ¬ Binary.LeftInversible Odbas.SymmetricInterval.mean :=
  halfway.not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible Odbas.SymmetricInterval.mean :=
  halfway.not_rightInversible

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.SymmetricInterval.mean :=
  halfway.not_weaklyInversible

theorem regular : Binary.Regular Odbas.SymmetricInterval.mean := Averages.regular halfway.average

theorem uniquely_regular : Binary.UniquelyRegular Odbas.SymmetricInterval.mean :=
  halfway.uniquelyRegular

theorem left_cancellative : Binary.LeftCancellative Odbas.SymmetricInterval.mean :=
  halfway.leftCancellative

theorem right_cancellative : Binary.RightCancellative Odbas.SymmetricInterval.mean :=
  halfway.rightCancellative

theorem associative : ¬ Binary.Associative Odbas.SymmetricInterval.mean := halfway.not_associative

theorem flexible : Binary.Flexible Odbas.SymmetricInterval.mean :=
  Averages.flexible halfway.average

theorem commutative : Binary.Commutative Odbas.SymmetricInterval.mean :=
  Averages.commutative halfway.average

theorem centerless : ¬ Binary.Centerless Odbas.SymmetricInterval.mean := halfway.not_centerless

theorem anticommutative : ¬ Binary.Anticommutative Odbas.SymmetricInterval.mean :=
  halfway.not_anticommutative

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.SymmetricInterval.mean :=
  halfway.not_leftAnticommutative

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.SymmetricInterval.mean :=
  halfway.not_rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant Odbas.SymmetricInterval.mean := halfway.not_absorbant

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.SymmetricInterval.mean :=
  halfway.not_leftAbsorbant

theorem right_absorbant : ¬ Binary.RightAbsorbant Odbas.SymmetricInterval.mean :=
  halfway.not_rightAbsorbant

theorem idempotent : Binary.Idempotent Odbas.SymmetricInterval.mean :=
  Averages.idempotent halfway.average

theorem conservative : ¬ Binary.Conservative Odbas.SymmetricInterval.mean :=
  halfway.not_conservative

theorem unipotent : ¬ Binary.Unipotent Odbas.SymmetricInterval.mean := halfway.not_unipotent

theorem periodic : ¬ Binary.Periodic Odbas.SymmetricInterval.mean := halfway.not_periodic

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.SymmetricInterval.mean :=
  halfway.not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.SymmetricInterval.mean :=
  halfway.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar Odbas.SymmetricInterval.mean := halfway.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar Odbas.SymmetricInterval.mean := halfway.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero Odbas.SymmetricInterval.mean := halfway.not_leftZero

theorem right_zero : ¬ Binary.RightZero Odbas.SymmetricInterval.mean := halfway.not_rightZero

theorem left_autodistributive : Binary.LeftAutodistributive Odbas.SymmetricInterval.mean :=
  Averages.leftAutodistributive halfway.average

theorem right_autodistributive : Binary.RightAutodistributive Odbas.SymmetricInterval.mean :=
  Averages.rightAutodistributive halfway.average

theorem moufang : ¬ Binary.Moufang Odbas.SymmetricInterval.mean := halfway.not_moufang

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.SymmetricInterval.mean :=
  halfway.not_leftAlternative

theorem right_alternative : ¬ Binary.RightAlternative Odbas.SymmetricInterval.mean :=
  halfway.not_rightAlternative

theorem left_semimedial : Binary.LeftSemimedial Odbas.SymmetricInterval.mean :=
  Averages.leftSemimedial halfway.average

theorem right_semimedial : Binary.RightSemimedial Odbas.SymmetricInterval.mean :=
  Averages.rightSemimedial halfway.average

theorem medial : Binary.Medial Odbas.SymmetricInterval.mean := Averages.medial halfway.average

theorem jordan_identity : Binary.JordanIdentity Odbas.SymmetricInterval.mean :=
  Averages.jordanIdentity halfway.average

theorem central : ¬ Binary.Central Odbas.SymmetricInterval.mean := halfway.not_central

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.SymmetricInterval.mean :=
  halfway.not_leftDivisible (a := zero) (b := one) fun x h => by
  have := x.2; simp only [one, zero] at h; linarith

theorem right_divisible : ¬ Binary.RightDivisible Odbas.SymmetricInterval.mean :=
  halfway.not_rightDivisible (a := zero) (b := one) fun x h => by
  have := x.2; simp only [one, zero] at h; linarith

theorem rigid : ¬ Binary.Rigid Odbas.SymmetricInterval.mean :=
  Symmetries.not_rigid (fun x => ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩) (fun a => Subtype.ext (neg_neg a.1)) (fun a b => Subtype.ext (by show -((a.1 + b.1) / 2) = (-a.1 + -b.1) / 2; ring)) (a := ⟨1 / 2, by norm_num⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.interval_11.mean
