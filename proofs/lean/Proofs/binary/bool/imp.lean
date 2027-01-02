import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ⇒) -/

namespace binary.bool.imp
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.imp := by decide
theorem unital : ¬ Unital Odbas.Bool.imp := by decide
theorem left_unital : LeftUnital Odbas.Bool.imp := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.imp := by decide
theorem inversible : ¬ Inversible Odbas.Bool.imp := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.imp := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.imp := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Bool.imp := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.imp := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.imp := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.imp := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.imp := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.imp := by decide
theorem associative : ¬ Associative Odbas.Bool.imp := by decide
theorem flexible : ¬ Flexible Odbas.Bool.imp := by decide
theorem commutative : ¬ Commutative Odbas.Bool.imp := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.imp := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.imp := by decide
theorem right_absorbant : RightAbsorbant Odbas.Bool.imp := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.imp := by decide
theorem unipotent : Unipotent Odbas.Bool.imp := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Bool.imp := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.imp := by decide
theorem well_defined : WellDefined Odbas.Bool.imp := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.imp := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.imp := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Bool.imp := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Bool.imp := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.imp := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.imp := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Bool.imp := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Bool.imp := by decide
theorem medial : ¬ Medial Odbas.Bool.imp := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.imp := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.imp := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.imp := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.imp := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.imp := by decide
theorem conservative : ¬ Conservative Odbas.Bool.imp := by decide
theorem central : ¬ Central Odbas.Bool.imp := by decide
theorem regular : Regular Odbas.Bool.imp := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.imp := by decide
theorem moufang : ¬ Moufang Odbas.Bool.imp := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Bool.imp := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.imp :=
  fun h => absurd (h false 0 1) (by decide)

theorem rigid : Binary.Rigid Odbas.Bool.imp :=
  by decide

end binary.bool.imp
