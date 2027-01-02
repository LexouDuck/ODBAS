import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Averages
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], mean_H) -/

namespace binary.interval_01.mean_harmonic
open Odbas Odbas.UnitInterval

private theorem harmonic : Averages.Harmonic Odbas.UnitInterval.harmonicMean
    Subtype.val zero half one := harmonicMean_harmonic

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.harmonicMean := Averages.wellDefined

theorem closed : Binary.Closed Odbas.UnitInterval.harmonicMean := Averages.closed

theorem unital : ¬ Binary.Unital Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_unital

theorem left_unital : ¬ Binary.LeftUnital Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_rightUnital

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_inversible

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_rightInversible

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_weaklyInversible

theorem regular : Binary.Regular Odbas.UnitInterval.harmonicMean :=
  Averages.regular harmonic.average

theorem uniquely_regular : Binary.UniquelyRegular Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.uniquelyRegular

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_leftCancellative

theorem left_cancellative_except :
    Binary.Except.LeftCancellative Odbas.UnitInterval.harmonicMean ⟨0, by norm_num⟩ :=
  fun _ _ _ h _ _ => harmonic.cancel h

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_rightCancellative

theorem right_cancellative_except :
    Binary.Except.RightCancellative Odbas.UnitInterval.harmonicMean ⟨0, by norm_num⟩ :=
  fun a b c h _ _ k => harmonic.cancel h <|
  (harmonic.average.commutative a b).trans (k.trans (harmonic.average.commutative c a))

theorem associative : ¬ Binary.Associative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_associative

theorem flexible : Binary.Flexible Odbas.UnitInterval.harmonicMean :=
  Averages.flexible harmonic.average

theorem commutative : Binary.Commutative Odbas.UnitInterval.harmonicMean :=
  Averages.commutative harmonic.average

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_centerless

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_anticommutative

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_leftAnticommutative

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_rightAnticommutative

theorem absorbant : Binary.Absorbant Odbas.UnitInterval.harmonicMean := harmonic.zeroed.absorbant

theorem left_absorbant : Binary.LeftAbsorbant Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.leftAbsorbant

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.rightAbsorbant

theorem idempotent : Binary.Idempotent Odbas.UnitInterval.harmonicMean :=
  Averages.idempotent harmonic.average

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_conservative

theorem unipotent : ¬ Binary.Unipotent Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_unipotent

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_periodic

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_leftZero

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_rightZero

theorem left_autodistributive : Binary.LeftAutodistributive Odbas.UnitInterval.harmonicMean :=
  Averages.leftAutodistributive harmonic.average

theorem right_autodistributive : Binary.RightAutodistributive Odbas.UnitInterval.harmonicMean :=
  Averages.rightAutodistributive harmonic.average

theorem moufang : ¬ Binary.Moufang Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_moufang

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_leftAlternative

theorem right_alternative : ¬ Binary.RightAlternative Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_rightAlternative

theorem left_semimedial : Binary.LeftSemimedial Odbas.UnitInterval.harmonicMean :=
  Averages.leftSemimedial harmonic.average

theorem right_semimedial : Binary.RightSemimedial Odbas.UnitInterval.harmonicMean :=
  Averages.rightSemimedial harmonic.average

theorem medial : Binary.Medial Odbas.UnitInterval.harmonicMean := Averages.medial harmonic.average

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.harmonicMean :=
  Averages.jordanIdentity harmonic.average

theorem central : ¬ Binary.Central Odbas.UnitInterval.harmonicMean := harmonic.zeroed.not_central

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_leftDivisible

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.harmonicMean :=
  harmonic.zeroed.not_rightDivisible

theorem left_regular : ¬ Binary.LeftRegular Odbas.UnitInterval.harmonicMean :=
  fun h => by
  have h := congrArg Subtype.val (h ⟨1, by norm_num⟩ ⟨1 / 3, by norm_num⟩)
  norm_num [UnitInterval.harmonicMean] at h

theorem rigid : ¬ Binary.Rigid Odbas.UnitInterval.harmonicMean :=
  Symmetries.unit_harmonic

end binary.interval_01.mean_harmonic
