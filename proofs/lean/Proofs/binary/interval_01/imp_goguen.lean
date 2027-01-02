import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.NearMisses
import Odbas.RealSymmetries
import Odbas.Symmetries
import Odbas.UnitInterval

/-! ([0;1], ⇒_Π) -/

namespace binary.interval_01.imp_goguen
open Odbas Odbas.UnitInterval

theorem well_defined : Binary.WellDefined Odbas.UnitInterval.goguen :=
  Implications.wellDefined goguen_implication

theorem closed : Binary.Closed Odbas.UnitInterval.goguen := Implications.closed goguen_implication

theorem unital : ¬ Binary.Unital Odbas.UnitInterval.goguen :=
  Implications.not_unital goguen_implication

theorem left_unital : Binary.LeftUnital Odbas.UnitInterval.goguen :=
  Implications.leftUnital goguen_implication

theorem right_unital : ¬ Binary.RightUnital Odbas.UnitInterval.goguen :=
  Implications.not_rightUnital goguen_implication

theorem inversible : ¬ Binary.Inversible Odbas.UnitInterval.goguen :=
  Implications.not_inversible goguen_implication

theorem left_inversible : ¬ Binary.LeftInversible Odbas.UnitInterval.goguen :=
  Implications.not_leftInversible goguen_implication

theorem right_inversible : ¬ Binary.RightInversible Odbas.UnitInterval.goguen :=
  Implications.not_rightInversible goguen_implication

theorem weakly_inversible : Binary.WeaklyInversible Odbas.UnitInterval.goguen :=
  Implications.weaklyInversible goguen_implication

theorem regular : Binary.Regular Odbas.UnitInterval.goguen :=
  Implications.regular goguen_implication

theorem uniquely_regular : ¬ Binary.UniquelyRegular Odbas.UnitInterval.goguen :=
  Implications.not_uniquelyRegular goguen_implication

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.UnitInterval.goguen :=
  Implications.regular_not_unique goguen_implication

theorem left_cancellative : ¬ Binary.LeftCancellative Odbas.UnitInterval.goguen :=
  Implications.not_leftCancellative goguen_implication

theorem right_cancellative : ¬ Binary.RightCancellative Odbas.UnitInterval.goguen :=
  Implications.not_rightCancellative goguen_implication

theorem associative : ¬ Binary.Associative Odbas.UnitInterval.goguen :=
  Implications.not_associative goguen_implication

theorem flexible : ¬ Binary.Flexible Odbas.UnitInterval.goguen :=
  Implications.not_flexible goguen_implication

theorem commutative : ¬ Binary.Commutative Odbas.UnitInterval.goguen :=
  Implications.not_commutative goguen_implication

theorem centerless : ¬ Binary.Centerless Odbas.UnitInterval.goguen :=
  Implications.not_centerless goguen_implication

theorem anticommutative : ¬ Binary.Anticommutative Odbas.UnitInterval.goguen :=
  Implications.not_anticommutative goguen_implication

theorem left_anticommutative : ¬ Binary.LeftAnticommutative Odbas.UnitInterval.goguen :=
  Implications.not_leftAnticommutative goguen_implication

theorem right_anticommutative : ¬ Binary.RightAnticommutative Odbas.UnitInterval.goguen :=
  Implications.not_rightAnticommutative goguen_implication

theorem absorbant : ¬ Binary.Absorbant Odbas.UnitInterval.goguen :=
  Implications.not_absorbant goguen_implication

theorem left_absorbant : ¬ Binary.LeftAbsorbant Odbas.UnitInterval.goguen :=
  Implications.not_leftAbsorbant goguen_implication

theorem right_absorbant : Binary.RightAbsorbant Odbas.UnitInterval.goguen :=
  Implications.rightAbsorbant goguen_implication

theorem idempotent : ¬ Binary.Idempotent Odbas.UnitInterval.goguen :=
  Implications.not_idempotent goguen_implication

theorem conservative : ¬ Binary.Conservative Odbas.UnitInterval.goguen :=
  Implications.not_conservative goguen_implication

theorem unipotent : Binary.Unipotent Odbas.UnitInterval.goguen :=
  Implications.unipotent goguen_implication

theorem periodic : ¬ Binary.Periodic Odbas.UnitInterval.goguen :=
  Implications.not_periodic goguen_implication

theorem left_zeropotent : Binary.LeftZeropotent Odbas.UnitInterval.goguen :=
  Implications.leftZeropotent goguen_implication

theorem right_zeropotent : ¬ Binary.RightZeropotent Odbas.UnitInterval.goguen :=
  Implications.not_rightZeropotent goguen_implication

theorem left_unar : ¬ Binary.LeftUnar Odbas.UnitInterval.goguen :=
  Implications.not_leftUnar goguen_implication

theorem right_unar : ¬ Binary.RightUnar Odbas.UnitInterval.goguen :=
  Implications.not_rightUnar goguen_implication

theorem left_zero : ¬ Binary.LeftZero Odbas.UnitInterval.goguen :=
  Implications.not_leftZero goguen_implication

theorem right_zero : ¬ Binary.RightZero Odbas.UnitInterval.goguen :=
  Implications.not_rightZero goguen_implication

theorem right_autodistributive : ¬ Binary.RightAutodistributive Odbas.UnitInterval.goguen :=
  Implications.not_rightAutodistributive goguen_implication

theorem moufang : ¬ Binary.Moufang Odbas.UnitInterval.goguen :=
  Implications.not_moufang goguen_implication

theorem left_alternative : ¬ Binary.LeftAlternative Odbas.UnitInterval.goguen :=
  Implications.not_leftAlternative goguen_implication

theorem right_alternative : ¬ Binary.RightAlternative Odbas.UnitInterval.goguen :=
  Implications.not_rightAlternative goguen_implication

theorem power_associative : ¬ Binary.PowerAssociative Odbas.UnitInterval.goguen :=
  Implications.not_powerAssociative goguen_implication

theorem left_semimedial : ¬ Binary.LeftSemimedial Odbas.UnitInterval.goguen :=
  Implications.not_leftSemimedial goguen_implication

theorem right_semimedial : ¬ Binary.RightSemimedial Odbas.UnitInterval.goguen :=
  Implications.not_rightSemimedial goguen_implication

theorem medial : ¬ Binary.Medial Odbas.UnitInterval.goguen :=
  Implications.not_medial goguen_implication

theorem jordan_identity : Binary.JordanIdentity Odbas.UnitInterval.goguen :=
  Implications.jordanIdentity goguen_implication

theorem central : ¬ Binary.Central Odbas.UnitInterval.goguen :=
  Implications.not_central goguen_implication

theorem left_divisible : ¬ Binary.LeftDivisible Odbas.UnitInterval.goguen :=
  Implications.not_leftDivisible goguen_implication

theorem right_divisible : ¬ Binary.RightDivisible Odbas.UnitInterval.goguen :=
  Implications.not_rightDivisible goguen_implication

theorem left_autodistributive : ¬ Binary.LeftAutodistributive Odbas.UnitInterval.goguen :=
  goguen_not_leftAutodistributive

theorem rigid : ¬ Binary.Rigid Odbas.UnitInterval.goguen :=
  Symmetries.unit_goguen

end binary.interval_01.imp_goguen
