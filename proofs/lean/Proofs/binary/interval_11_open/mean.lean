import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.OpenInterval
import Odbas.Symmetries

/-! (]-1;1[, mean) -/

namespace binary.interval_11_open.mean
open Odbas Odbas.OpenInterval

private theorem halfway : Averages.Mean mean Subtype.val zero half := mean_mean

theorem well_defined : Binary.WellDefined Odbas.OpenInterval.mean := Averages.wellDefined

theorem closed : Binary.Closed Odbas.OpenInterval.mean := Averages.closed

theorem unital : ¬ Binary.Unital Odbas.OpenInterval.mean := halfway.not_unital

theorem left_unital : ¬ Binary.LeftUnital Odbas.OpenInterval.mean := halfway.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital Odbas.OpenInterval.mean := halfway.not_rightUnital

theorem inversible : ¬ Binary.Inversible Odbas.OpenInterval.mean := halfway.not_inversible

theorem left_inversible : ¬ Binary.LeftInversible Odbas.OpenInterval.mean :=
  halfway.not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible Odbas.OpenInterval.mean :=
  halfway.not_rightInversible

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.OpenInterval.mean :=
  halfway.not_weaklyInversible

theorem regular : Binary.Regular Odbas.OpenInterval.mean := Averages.regular halfway.average

theorem uniquely_regular : Binary.UniquelyRegular Odbas.OpenInterval.mean :=
  halfway.uniquelyRegular

theorem left_cancellative : Binary.LeftCancellative Odbas.OpenInterval.mean :=
  halfway.leftCancellative

theorem right_cancellative : Binary.RightCancellative Odbas.OpenInterval.mean :=
  halfway.rightCancellative

theorem associative : ¬ Binary.Associative Odbas.OpenInterval.mean := halfway.not_associative

theorem flexible : Binary.Flexible Odbas.OpenInterval.mean := Averages.flexible halfway.average

theorem commutative : Binary.Commutative Odbas.OpenInterval.mean :=
  Averages.commutative halfway.average

theorem centerless : ¬ Binary.Centerless Odbas.OpenInterval.mean := halfway.not_centerless

theorem anticommutative : ¬ Binary.Anticommutative Odbas.OpenInterval.mean :=
  halfway.not_anticommutative

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.OpenInterval.mean :=
  halfway.not_leftAnticommutative

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.OpenInterval.mean :=
  halfway.not_rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant Odbas.OpenInterval.mean := halfway.not_absorbant

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.OpenInterval.mean :=
  halfway.not_leftAbsorbant

theorem right_absorbant : ¬ Binary.RightAbsorbant Odbas.OpenInterval.mean :=
  halfway.not_rightAbsorbant

theorem idempotent : Binary.Idempotent Odbas.OpenInterval.mean :=
  Averages.idempotent halfway.average

theorem conservative : ¬ Binary.Conservative Odbas.OpenInterval.mean := halfway.not_conservative

theorem unipotent : ¬ Binary.Unipotent Odbas.OpenInterval.mean := halfway.not_unipotent

theorem periodic : ¬ Binary.Periodic Odbas.OpenInterval.mean := halfway.not_periodic

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.OpenInterval.mean :=
  halfway.not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.OpenInterval.mean :=
  halfway.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar Odbas.OpenInterval.mean := halfway.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar Odbas.OpenInterval.mean := halfway.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero Odbas.OpenInterval.mean := halfway.not_leftZero

theorem right_zero : ¬ Binary.RightZero Odbas.OpenInterval.mean := halfway.not_rightZero

theorem left_autodistributive : Binary.LeftAutodistributive Odbas.OpenInterval.mean :=
  Averages.leftAutodistributive halfway.average

theorem right_autodistributive : Binary.RightAutodistributive Odbas.OpenInterval.mean :=
  Averages.rightAutodistributive halfway.average

theorem moufang : ¬ Binary.Moufang Odbas.OpenInterval.mean := halfway.not_moufang

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.OpenInterval.mean :=
  halfway.not_leftAlternative

theorem right_alternative : ¬ Binary.RightAlternative Odbas.OpenInterval.mean :=
  halfway.not_rightAlternative

theorem left_semimedial : Binary.LeftSemimedial Odbas.OpenInterval.mean :=
  Averages.leftSemimedial halfway.average

theorem right_semimedial : Binary.RightSemimedial Odbas.OpenInterval.mean :=
  Averages.rightSemimedial halfway.average

theorem medial : Binary.Medial Odbas.OpenInterval.mean := Averages.medial halfway.average

theorem jordan_identity : Binary.JordanIdentity Odbas.OpenInterval.mean :=
  Averages.jordanIdentity halfway.average

theorem central : ¬ Binary.Central Odbas.OpenInterval.mean := halfway.not_central

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.OpenInterval.mean :=
  halfway.not_leftDivisible (a := minus) (b := half) fun x h => by
  have := x.2; simp only [minus, half] at h; linarith

theorem right_divisible : ¬ Binary.RightDivisible Odbas.OpenInterval.mean :=
  halfway.not_rightDivisible (a := minus) (b := half) fun x h => by
  have := x.2; simp only [minus, half] at h; linarith

theorem rigid : ¬ Binary.Rigid Odbas.OpenInterval.mean :=
  Symmetries.not_rigid (fun x => ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩) (fun a => Subtype.ext (neg_neg a.1)) (fun a b => Subtype.ext (by show -((a.1 + b.1) / 2) = (-a.1 + -b.1) / 2; ring)) (a := ⟨1 / 2, by norm_num⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.interval_11_open.mean
