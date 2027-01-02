import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ⤂) -/

namespace binary.bool.nconv
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.nconv := by decide
theorem unital : ¬ Unital Odbas.Bool.nconv := by decide
theorem left_unital : LeftUnital Odbas.Bool.nconv := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.nconv := by decide
theorem inversible : ¬ Inversible Odbas.Bool.nconv := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.nconv := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.nconv := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Bool.nconv := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.nconv := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.nconv := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.nconv := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.nconv := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.nconv := by decide
theorem associative : ¬ Associative Odbas.Bool.nconv := by decide
theorem flexible : ¬ Flexible Odbas.Bool.nconv := by decide
theorem commutative : ¬ Commutative Odbas.Bool.nconv := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.nconv := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.nconv := by decide
theorem right_absorbant : RightAbsorbant Odbas.Bool.nconv := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.nconv := by decide
theorem unipotent : Unipotent Odbas.Bool.nconv := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Bool.nconv := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.nconv := by decide
theorem well_defined : WellDefined Odbas.Bool.nconv := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.nconv := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.nconv := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Bool.nconv := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Bool.nconv := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.nconv := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.nconv := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Bool.nconv := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Bool.nconv := by decide
theorem medial : ¬ Medial Odbas.Bool.nconv := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.nconv := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.nconv := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.nconv := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.nconv := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.nconv := by decide
theorem conservative : ¬ Conservative Odbas.Bool.nconv := by decide
theorem central : ¬ Central Odbas.Bool.nconv := by decide
theorem regular : Regular Odbas.Bool.nconv := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.nconv := by decide
theorem moufang : ¬ Moufang Odbas.Bool.nconv := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Bool.nconv :=
  by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.nconv :=
  fun h => absurd (h true 0 1) (by decide)

theorem rigid : Binary.Rigid Odbas.Bool.nconv :=
  by decide

end binary.bool.nconv
