import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], mean) -/

namespace binary.interval_01.mean
open Odbas Odbas.UnitInterval

private theorem halfway : Averages.Mean Odbas.UnitInterval.mean
    Subtype.val zero one := mean_mean

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.mean := Averages.wellDefined

theorem closed : Binary.Closed Odbas.UnitInterval.mean := Averages.closed

theorem unital : ¬ Binary.Unital Odbas.UnitInterval.mean := halfway.not_unital

theorem left_unital : ¬ Binary.LeftUnital Odbas.UnitInterval.mean := halfway.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital Odbas.UnitInterval.mean := halfway.not_rightUnital

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.mean := halfway.not_inversible

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.mean :=
  halfway.not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.mean :=
  halfway.not_rightInversible

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.UnitInterval.mean :=
  halfway.not_weaklyInversible

theorem regular : Binary.Regular Odbas.UnitInterval.mean := Averages.regular halfway.average

theorem uniquely_regular : Binary.UniquelyRegular Odbas.UnitInterval.mean :=
  halfway.uniquelyRegular

theorem left_cancellative : Binary.LeftCancellative Odbas.UnitInterval.mean :=
  halfway.leftCancellative

theorem right_cancellative : Binary.RightCancellative Odbas.UnitInterval.mean :=
  halfway.rightCancellative

theorem associative : ¬ Binary.Associative Odbas.UnitInterval.mean := halfway.not_associative

theorem flexible : Binary.Flexible Odbas.UnitInterval.mean := Averages.flexible halfway.average

theorem commutative : Binary.Commutative Odbas.UnitInterval.mean :=
  Averages.commutative halfway.average

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.mean := halfway.not_centerless

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.mean :=
  halfway.not_anticommutative

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.mean :=
  halfway.not_leftAnticommutative

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.mean :=
  halfway.not_rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant Odbas.UnitInterval.mean := halfway.not_absorbant

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.UnitInterval.mean :=
  halfway.not_leftAbsorbant

theorem right_absorbant : ¬ Binary.RightAbsorbant Odbas.UnitInterval.mean :=
  halfway.not_rightAbsorbant

theorem idempotent : Binary.Idempotent Odbas.UnitInterval.mean :=
  Averages.idempotent halfway.average

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.mean := halfway.not_conservative

theorem unipotent : ¬ Binary.Unipotent Odbas.UnitInterval.mean := halfway.not_unipotent

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.mean := halfway.not_periodic

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.mean :=
  halfway.not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.mean :=
  halfway.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.mean := halfway.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.mean := halfway.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.mean := halfway.not_leftZero

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.mean := halfway.not_rightZero

theorem left_autodistributive : Binary.LeftAutodistributive Odbas.UnitInterval.mean :=
  Averages.leftAutodistributive halfway.average

theorem right_autodistributive : Binary.RightAutodistributive Odbas.UnitInterval.mean :=
  Averages.rightAutodistributive halfway.average

theorem moufang : ¬ Binary.Moufang Odbas.UnitInterval.mean := halfway.not_moufang

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.UnitInterval.mean :=
  halfway.not_leftAlternative

theorem right_alternative : ¬ Binary.RightAlternative Odbas.UnitInterval.mean :=
  halfway.not_rightAlternative

theorem left_semimedial : Binary.LeftSemimedial Odbas.UnitInterval.mean :=
  Averages.leftSemimedial halfway.average

theorem right_semimedial : Binary.RightSemimedial Odbas.UnitInterval.mean :=
  Averages.rightSemimedial halfway.average

theorem medial : Binary.Medial Odbas.UnitInterval.mean := Averages.medial halfway.average

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.mean :=
  Averages.jordanIdentity halfway.average

theorem central : ¬ Binary.Central Odbas.UnitInterval.mean := halfway.not_central

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.mean :=
  halfway.not_leftDivisible (a := one) (b := zero) fun x h => by
  have := x.2; simp only [one, zero] at h; linarith

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.mean :=
  halfway.not_rightDivisible (a := one) (b := zero) fun x h => by
  have := x.2; simp only [one, zero] at h; linarith

theorem rigid : ¬ Binary.Rigid Odbas.UnitInterval.mean :=
  Symmetries.not_rigid (fun x => ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩) (fun a => Subtype.ext (sub_sub_cancel 1 a.1)) (fun a b => Subtype.ext (by show 1 - (a.1 + b.1) / 2 = (1 - a.1 + (1 - b.1)) / 2; ring)) (a := ⟨1, by norm_num⟩) fun h => by have h := congrArg Subtype.val h; norm_num at h

end binary.interval_01.mean
