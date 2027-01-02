import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.GeometricMeans
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], mean_G) -/

namespace binary.interval_01.mean_geometric
open Odbas Odbas.UnitInterval

private theorem geometric : Averages.Zeroed geometricMean zero one half :=
  geometricMean_geometric.zeroed (fun a => a.2.1) rfl ne.symm half_ne_zero
    fun h => by have := congrArg Subtype.val h; norm_num [one, half] at this

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.geometricMean := Averages.wellDefined

theorem closed : Binary.Closed Odbas.UnitInterval.geometricMean := Averages.closed

theorem unital : ¬ Binary.Unital Odbas.UnitInterval.geometricMean := geometric.not_unital

theorem left_unital : ¬ Binary.LeftUnital Odbas.UnitInterval.geometricMean :=
  geometric.not_leftUnital

theorem right_unital : ¬ Binary.RightUnital Odbas.UnitInterval.geometricMean :=
  geometric.not_rightUnital

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.geometricMean :=
  geometric.not_inversible

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.geometricMean :=
  geometric.not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.geometricMean :=
  geometric.not_rightInversible

theorem weakly_inversible : ¬ Binary.WeaklyInversible Odbas.UnitInterval.geometricMean :=
  geometric.not_weaklyInversible

theorem regular : Binary.Regular Odbas.UnitInterval.geometricMean :=
  Averages.regular geometric.average

theorem uniquely_regular : Binary.UniquelyRegular Odbas.UnitInterval.geometricMean :=
  geometric.uniquelyRegular

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.geometricMean :=
  geometric.not_leftCancellative

theorem left_cancellative_except :
    Binary.Except.LeftCancellative Odbas.UnitInterval.geometricMean ⟨0, by norm_num⟩ :=
  fun _ _ _ h _ _ => geometric.cancel h

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.geometricMean :=
  geometric.not_rightCancellative

theorem right_cancellative_except :
    Binary.Except.RightCancellative Odbas.UnitInterval.geometricMean ⟨0, by norm_num⟩ :=
  fun a b c h _ _ k => geometric.cancel h <|
  (geometric.average.commutative a b).trans (k.trans (geometric.average.commutative c a))

theorem associative : ¬ Binary.Associative Odbas.UnitInterval.geometricMean :=
  geometric.not_associative

theorem flexible : Binary.Flexible Odbas.UnitInterval.geometricMean :=
  Averages.flexible geometric.average

theorem commutative : Binary.Commutative Odbas.UnitInterval.geometricMean :=
  Averages.commutative geometric.average

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.geometricMean :=
  geometric.not_centerless

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.geometricMean :=
  geometric.not_anticommutative

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.geometricMean :=
  geometric.not_leftAnticommutative

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.geometricMean :=
  geometric.not_rightAnticommutative

theorem absorbant : Binary.Absorbant Odbas.UnitInterval.geometricMean := geometric.absorbant

theorem left_absorbant : Binary.LeftAbsorbant Odbas.UnitInterval.geometricMean :=
  geometric.leftAbsorbant

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.geometricMean :=
  geometric.rightAbsorbant

theorem idempotent : Binary.Idempotent Odbas.UnitInterval.geometricMean :=
  Averages.idempotent geometric.average

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.geometricMean :=
  geometric.not_conservative

theorem unipotent : ¬ Binary.Unipotent Odbas.UnitInterval.geometricMean := geometric.not_unipotent

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.geometricMean := geometric.not_periodic

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.geometricMean :=
  geometric.not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.geometricMean :=
  geometric.not_rightZeropotent

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.geometricMean := geometric.not_leftUnar

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.geometricMean :=
  geometric.not_rightUnar

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.geometricMean := geometric.not_leftZero

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.geometricMean :=
  geometric.not_rightZero

theorem left_autodistributive : Binary.LeftAutodistributive Odbas.UnitInterval.geometricMean :=
  Averages.leftAutodistributive geometric.average

theorem right_autodistributive : Binary.RightAutodistributive Odbas.UnitInterval.geometricMean :=
  Averages.rightAutodistributive geometric.average

theorem moufang : ¬ Binary.Moufang Odbas.UnitInterval.geometricMean := geometric.not_moufang

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.UnitInterval.geometricMean :=
  geometric.not_leftAlternative

theorem right_alternative : ¬ Binary.RightAlternative Odbas.UnitInterval.geometricMean :=
  geometric.not_rightAlternative

theorem left_semimedial : Binary.LeftSemimedial Odbas.UnitInterval.geometricMean :=
  Averages.leftSemimedial geometric.average

theorem right_semimedial : Binary.RightSemimedial Odbas.UnitInterval.geometricMean :=
  Averages.rightSemimedial geometric.average

theorem medial : Binary.Medial Odbas.UnitInterval.geometricMean :=
  Averages.medial geometric.average

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.geometricMean :=
  Averages.jordanIdentity geometric.average

theorem central : ¬ Binary.Central Odbas.UnitInterval.geometricMean := geometric.not_central

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.geometricMean :=
  geometric.not_leftDivisible

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.geometricMean :=
  geometric.not_rightDivisible

theorem left_regular : ¬ Binary.LeftRegular Odbas.UnitInterval.geometricMean :=
  fun h => by
  -- √(√(1 × 1/16) × 1) = 1/2
  have h := congrArg Subtype.val (h ⟨1, by norm_num⟩ ⟨1 / 16, by norm_num⟩)
  have h : √(√(1 * (1 / 16)) * 1) = √(1 * (1 / 16) : ℝ) := h
  rw [mul_one, one_mul, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  norm_num at h

theorem rigid : ¬ Binary.Rigid Odbas.UnitInterval.geometricMean :=
  Symmetries.unit_geometric

end binary.interval_01.mean_geometric
