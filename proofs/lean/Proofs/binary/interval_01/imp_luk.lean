import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.NearMisses
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], ⇒_Ł) -/

namespace binary.interval_01.imp_luk
open Odbas Odbas.UnitInterval

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.lukasiewicz :=
  Implications.wellDefined lukasiewicz_implication

theorem closed : Binary.Closed Odbas.UnitInterval.lukasiewicz :=
  Implications.closed lukasiewicz_implication

theorem unital : ¬ Binary.Unital Odbas.UnitInterval.lukasiewicz :=
  Implications.not_unital lukasiewicz_implication

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.lukasiewicz :=
  Implications.leftUnital lukasiewicz_implication

theorem right_unital : ¬ Binary.RightUnital Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightUnital lukasiewicz_implication

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.lukasiewicz :=
  Implications.not_inversible lukasiewicz_implication

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftInversible lukasiewicz_implication

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightInversible lukasiewicz_implication

theorem weakly_inversible : Binary.WeaklyInversible Odbas.UnitInterval.lukasiewicz :=
  Implications.weaklyInversible lukasiewicz_implication

theorem regular : Binary.Regular Odbas.UnitInterval.lukasiewicz :=
  Implications.regular lukasiewicz_implication

theorem uniquely_regular : ¬ Binary.UniquelyRegular Odbas.UnitInterval.lukasiewicz :=
  Implications.not_uniquelyRegular lukasiewicz_implication

theorem uniquely_regular_not_unique :
    Binary.NotUnique.UniquelyRegular Odbas.UnitInterval.lukasiewicz :=
  Implications.regular_not_unique lukasiewicz_implication

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftCancellative lukasiewicz_implication

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightCancellative lukasiewicz_implication

theorem associative : ¬ Binary.Associative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_associative lukasiewicz_implication

theorem flexible : ¬ Binary.Flexible Odbas.UnitInterval.lukasiewicz :=
  Implications.not_flexible lukasiewicz_implication

theorem commutative : ¬ Binary.Commutative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_commutative lukasiewicz_implication

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.lukasiewicz :=
  Implications.not_centerless lukasiewicz_implication

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_anticommutative lukasiewicz_implication

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftAnticommutative lukasiewicz_implication

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightAnticommutative lukasiewicz_implication

theorem absorbant : ¬ Binary.Absorbant Odbas.UnitInterval.lukasiewicz :=
  Implications.not_absorbant lukasiewicz_implication

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftAbsorbant lukasiewicz_implication

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.lukasiewicz :=
  Implications.rightAbsorbant lukasiewicz_implication

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.lukasiewicz :=
  Implications.not_idempotent lukasiewicz_implication

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_conservative lukasiewicz_implication

theorem unipotent : Binary.Unipotent Odbas.UnitInterval.lukasiewicz :=
  Implications.unipotent lukasiewicz_implication

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.lukasiewicz :=
  Implications.not_periodic lukasiewicz_implication

theorem left_zeropotent : Binary.LeftZeropotent Odbas.UnitInterval.lukasiewicz :=
  Implications.leftZeropotent lukasiewicz_implication

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightZeropotent lukasiewicz_implication

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftUnar lukasiewicz_implication

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightUnar lukasiewicz_implication

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftZero lukasiewicz_implication

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightZero lukasiewicz_implication

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightAutodistributive lukasiewicz_implication

theorem moufang : ¬ Binary.Moufang Odbas.UnitInterval.lukasiewicz :=
  Implications.not_moufang lukasiewicz_implication

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftAlternative lukasiewicz_implication

theorem right_alternative : ¬ Binary.RightAlternative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightAlternative lukasiewicz_implication

theorem power_associative : ¬ Binary.PowerAssociative Odbas.UnitInterval.lukasiewicz :=
  Implications.not_powerAssociative lukasiewicz_implication

theorem left_semimedial : ¬ Binary.LeftSemimedial Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftSemimedial lukasiewicz_implication

theorem right_semimedial : ¬ Binary.RightSemimedial Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightSemimedial lukasiewicz_implication

theorem medial : ¬ Binary.Medial Odbas.UnitInterval.lukasiewicz :=
  Implications.not_medial lukasiewicz_implication

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.lukasiewicz :=
  Implications.jordanIdentity lukasiewicz_implication

theorem central : ¬ Binary.Central Odbas.UnitInterval.lukasiewicz :=
  Implications.not_central lukasiewicz_implication

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.lukasiewicz :=
  Implications.not_leftDivisible lukasiewicz_implication

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.lukasiewicz :=
  Implications.not_rightDivisible lukasiewicz_implication

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.UnitInterval.lukasiewicz :=
  lukasiewicz_not_leftAutodistributive

theorem rigid : Binary.Rigid Odbas.UnitInterval.lukasiewicz :=
  Symmetries.unit_imp

end binary.interval_01.imp_luk
