import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ⤃) -/

namespace binary.bool.nimp
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.nimp := by decide
theorem unital : ¬ Unital Odbas.Bool.nimp := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.nimp := by decide
theorem right_unital : RightUnital Odbas.Bool.nimp := by decide
theorem inversible : ¬ Inversible Odbas.Bool.nimp := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.nimp := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.nimp := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Bool.nimp := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.nimp := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.nimp := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.nimp := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.nimp := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.nimp := by decide
theorem associative : ¬ Associative Odbas.Bool.nimp := by decide
theorem flexible : ¬ Flexible Odbas.Bool.nimp := by decide
theorem commutative : ¬ Commutative Odbas.Bool.nimp := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.nimp := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Bool.nimp := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.nimp := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.nimp := by decide
theorem unipotent : Unipotent Odbas.Bool.nimp := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.nimp := by decide
theorem right_zeropotent : RightZeropotent Odbas.Bool.nimp := by decide
theorem well_defined : WellDefined Odbas.Bool.nimp := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.nimp := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.nimp := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Bool.nimp := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Bool.nimp := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.nimp := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.nimp := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Bool.nimp := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Bool.nimp := by decide
theorem medial : ¬ Medial Odbas.Bool.nimp := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.nimp := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.nimp := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.nimp := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.nimp := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.nimp := by decide
theorem conservative : ¬ Conservative Odbas.Bool.nimp := by decide
theorem central : ¬ Central Odbas.Bool.nimp := by decide
theorem regular : ¬ Regular Odbas.Bool.nimp := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.nimp := by decide
theorem moufang : ¬ Moufang Odbas.Bool.nimp := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.nimp :=
  fun h => absurd (h true 0 1) (by decide)

theorem rigid : Binary.Rigid Odbas.Bool.nimp :=
  by decide

end binary.bool.nimp
