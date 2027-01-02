import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.NearMisses
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], ⇒_G) -/

namespace binary.interval_01.imp_godel
open Odbas Odbas.UnitInterval

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.godel :=
  Implications.wellDefined godel_implication

theorem closed : Binary.Closed Odbas.UnitInterval.godel := Implications.closed godel_implication

theorem unital : ¬ Binary.Unital Odbas.UnitInterval.godel :=
  Implications.not_unital godel_implication

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.godel :=
  Implications.leftUnital godel_implication

theorem right_unital : ¬ Binary.RightUnital Odbas.UnitInterval.godel :=
  Implications.not_rightUnital godel_implication

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.godel :=
  Implications.not_inversible godel_implication

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.godel :=
  Implications.not_leftInversible godel_implication

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.godel :=
  Implications.not_rightInversible godel_implication

theorem weakly_inversible : Binary.WeaklyInversible Odbas.UnitInterval.godel :=
  Implications.weaklyInversible godel_implication

theorem regular : Binary.Regular Odbas.UnitInterval.godel :=
  Implications.regular godel_implication

theorem uniquely_regular : ¬ Binary.UniquelyRegular Odbas.UnitInterval.godel :=
  Implications.not_uniquelyRegular godel_implication

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.UnitInterval.godel :=
  Implications.regular_not_unique godel_implication

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.godel :=
  Implications.not_leftCancellative godel_implication

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.godel :=
  Implications.not_rightCancellative godel_implication

theorem associative : ¬ Binary.Associative Odbas.UnitInterval.godel :=
  Implications.not_associative godel_implication

theorem flexible : ¬ Binary.Flexible Odbas.UnitInterval.godel :=
  Implications.not_flexible godel_implication

theorem commutative : ¬ Binary.Commutative Odbas.UnitInterval.godel :=
  Implications.not_commutative godel_implication

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.godel :=
  Implications.not_centerless godel_implication

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.godel :=
  Implications.not_anticommutative godel_implication

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.godel :=
  Implications.not_leftAnticommutative godel_implication

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.godel :=
  Implications.not_rightAnticommutative godel_implication

theorem absorbant : ¬ Binary.Absorbant Odbas.UnitInterval.godel :=
  Implications.not_absorbant godel_implication

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.UnitInterval.godel :=
  Implications.not_leftAbsorbant godel_implication

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.godel :=
  Implications.rightAbsorbant godel_implication

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.godel :=
  Implications.not_idempotent godel_implication

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.godel :=
  Implications.not_conservative godel_implication

theorem unipotent : Binary.Unipotent Odbas.UnitInterval.godel :=
  Implications.unipotent godel_implication

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.godel :=
  Implications.not_periodic godel_implication

theorem left_zeropotent : Binary.LeftZeropotent Odbas.UnitInterval.godel :=
  Implications.leftZeropotent godel_implication

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.godel :=
  Implications.not_rightZeropotent godel_implication

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.godel :=
  Implications.not_leftUnar godel_implication

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.godel :=
  Implications.not_rightUnar godel_implication

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.godel :=
  Implications.not_leftZero godel_implication

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.godel :=
  Implications.not_rightZero godel_implication

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.godel :=
  Implications.not_rightAutodistributive godel_implication

theorem moufang : ¬ Binary.Moufang Odbas.UnitInterval.godel :=
  Implications.not_moufang godel_implication

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.UnitInterval.godel :=
  Implications.not_leftAlternative godel_implication

theorem right_alternative : ¬ Binary.RightAlternative Odbas.UnitInterval.godel :=
  Implications.not_rightAlternative godel_implication

theorem power_associative : ¬ Binary.PowerAssociative Odbas.UnitInterval.godel :=
  Implications.not_powerAssociative godel_implication

theorem left_semimedial : ¬ Binary.LeftSemimedial Odbas.UnitInterval.godel :=
  Implications.not_leftSemimedial godel_implication

theorem right_semimedial : ¬ Binary.RightSemimedial Odbas.UnitInterval.godel :=
  Implications.not_rightSemimedial godel_implication

theorem medial : ¬ Binary.Medial Odbas.UnitInterval.godel :=
  Implications.not_medial godel_implication

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.godel :=
  Implications.jordanIdentity godel_implication

theorem central : ¬ Binary.Central Odbas.UnitInterval.godel :=
  Implications.not_central godel_implication

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.godel :=
  Implications.not_leftDivisible godel_implication

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.godel :=
  Implications.not_rightDivisible godel_implication

theorem left_autodistributive : Binary.LeftAutodistributive Odbas.UnitInterval.godel :=
  godel_leftAutodistributive

theorem rigid : ¬ Binary.Rigid Odbas.UnitInterval.godel :=
  Symmetries.unit_godel

end binary.interval_01.imp_godel
