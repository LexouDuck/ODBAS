import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ⇐) -/

namespace binary.bool.conv
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.conv := by decide
theorem unital : ¬ Unital Odbas.Bool.conv := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.conv := by decide
theorem right_unital : RightUnital Odbas.Bool.conv := by decide
theorem inversible : ¬ Inversible Odbas.Bool.conv := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.conv := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.conv := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Bool.conv := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.conv := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.conv := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.conv := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.conv := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.conv := by decide
theorem associative : ¬ Associative Odbas.Bool.conv := by decide
theorem flexible : ¬ Flexible Odbas.Bool.conv := by decide
theorem commutative : ¬ Commutative Odbas.Bool.conv := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.conv := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Bool.conv := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.conv := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.conv := by decide
theorem unipotent : Unipotent Odbas.Bool.conv := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.conv := by decide
theorem right_zeropotent : RightZeropotent Odbas.Bool.conv := by decide
theorem well_defined : WellDefined Odbas.Bool.conv := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.conv := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.conv := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Bool.conv := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Bool.conv := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.conv := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.conv := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Bool.conv := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Bool.conv := by decide
theorem medial : ¬ Medial Odbas.Bool.conv := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.conv := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.conv := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.conv := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.conv := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.conv := by decide
theorem conservative : ¬ Conservative Odbas.Bool.conv := by decide
theorem central : ¬ Central Odbas.Bool.conv := by decide
theorem regular : ¬ Regular Odbas.Bool.conv := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.conv := by decide
theorem moufang : ¬ Moufang Odbas.Bool.conv := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.conv :=
  fun h => absurd (h false 0 1) (by decide)

theorem rigid : Binary.Rigid Odbas.Bool.conv :=
  by decide

end binary.bool.conv
