import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Distances
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], dist) -/

namespace binary.interval_01.distance
open Odbas Odbas.UnitInterval

private theorem far : Distances.Distance Odbas.UnitInterval.distance
    Subtype.val zero := distance_distance

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.distance := far.wellDefined

theorem closed : Binary.Closed Odbas.UnitInterval.distance := far.closed

theorem unital : Binary.Unital Odbas.UnitInterval.distance := far.unital

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.distance := far.leftUnital

theorem right_unital : Binary.RightUnital Odbas.UnitInterval.distance := far.rightUnital

theorem inversible : Binary.Inversible Odbas.UnitInterval.distance := far.inversible

theorem left_inversible : Binary.LeftInversible Odbas.UnitInterval.distance := far.leftInversible

theorem right_inversible : Binary.RightInversible Odbas.UnitInterval.distance :=
  far.rightInversible

theorem weakly_inversible : Binary.WeaklyInversible Odbas.UnitInterval.distance :=
  far.weaklyInversible

theorem regular : Binary.Regular Odbas.UnitInterval.distance := far.regular

theorem uniquely_regular : Binary.UniquelyRegular Odbas.UnitInterval.distance :=
  far.uniquelyRegular

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.distance :=
  far.not_leftCancellative half_positive half_double

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.distance :=
  far.not_rightCancellative half_positive half_double

theorem associative : ¬ Binary.Associative Odbas.UnitInterval.distance :=
  far.not_associative half_positive half_double

theorem flexible : Binary.Flexible Odbas.UnitInterval.distance := far.flexible

theorem commutative : Binary.Commutative Odbas.UnitInterval.distance := far.commutative

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.distance :=
  far.not_centerless half_positive

theorem anticommutative : Binary.Anticommutative Odbas.UnitInterval.distance :=
  far.anticommutative

theorem left_anticommutative : Binary.LeftAnticommutative Odbas.UnitInterval.distance :=
  far.leftAnticommutative

theorem right_anticommutative : Binary.RightAnticommutative Odbas.UnitInterval.distance :=
  far.rightAnticommutative

theorem absorbant : ¬ Binary.Absorbant Odbas.UnitInterval.distance :=
  far.not_absorbant half_positive

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.UnitInterval.distance :=
  far.not_leftAbsorbant half_positive

theorem right_absorbant : ¬ Binary.RightAbsorbant Odbas.UnitInterval.distance :=
  far.not_rightAbsorbant half_positive

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.distance :=
  far.not_idempotent half_positive

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.distance :=
  far.not_conservative half_positive

theorem unipotent : Binary.Unipotent Odbas.UnitInterval.distance := far.unipotent

theorem periodic : Binary.Periodic Odbas.UnitInterval.distance := far.periodic

theorem left_zeropotent : ¬ Binary.LeftZeropotent Odbas.UnitInterval.distance :=
  far.not_leftZeropotent half_positive

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.distance :=
  far.not_rightZeropotent half_positive

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.distance :=
  far.not_leftUnar half_positive

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.distance :=
  far.not_rightUnar half_positive

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.distance :=
  far.not_leftZero half_positive

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.distance :=
  far.not_rightZero half_positive

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.UnitInterval.distance :=
  far.not_leftAutodistributive half_positive

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.distance :=
  far.not_rightAutodistributive half_positive

theorem moufang : ¬ Binary.Moufang Odbas.UnitInterval.distance :=
  far.not_moufang half_positive half_double

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.UnitInterval.distance :=
  far.not_leftAlternative half_positive half_double

theorem right_alternative : ¬ Binary.RightAlternative Odbas.UnitInterval.distance :=
  far.not_rightAlternative half_positive half_double

theorem power_associative : Binary.PowerAssociative Odbas.UnitInterval.distance :=
  far.powerAssociative

theorem left_semimedial : ¬ Binary.LeftSemimedial Odbas.UnitInterval.distance :=
  far.not_leftSemimedial half_positive half_double

theorem right_semimedial : ¬ Binary.RightSemimedial Odbas.UnitInterval.distance :=
  far.not_rightSemimedial half_positive half_double

theorem medial : ¬ Binary.Medial Odbas.UnitInterval.distance :=
  far.not_medial half_positive half_double

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.distance := far.jordanIdentity

theorem central : ¬ Binary.Central Odbas.UnitInterval.distance := far.not_central half_positive

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.distance :=
  far.not_leftDivisible half_positive half_double

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.distance :=
  far.not_rightDivisible half_positive half_double

theorem rigid : Binary.Rigid Odbas.UnitInterval.distance :=
  Symmetries.unit_distance

end binary.interval_01.distance
