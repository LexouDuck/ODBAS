import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ⊢) -/

namespace binary.bool.right
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.right := by decide
theorem unital : ¬ Unital Odbas.Bool.right := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.right := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.right := by decide
theorem inversible : ¬ Inversible Odbas.Bool.right := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.right := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.right := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.right := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.right := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.right := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.right := by decide
theorem left_cancellative : LeftCancellative Odbas.Bool.right := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.right := by decide
theorem associative : Associative Odbas.Bool.right := by decide
theorem flexible : Flexible Odbas.Bool.right := by decide
theorem commutative : ¬ Commutative Odbas.Bool.right := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.right := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.right := by decide
theorem right_absorbant : RightAbsorbant Odbas.Bool.right := by decide
theorem idempotent : Idempotent Odbas.Bool.right := by decide
theorem unipotent : ¬ Unipotent Odbas.Bool.right := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Bool.right := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.right := by decide
theorem well_defined : WellDefined Odbas.Bool.right := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.right := by decide
theorem right_unar : RightUnar Odbas.Bool.right := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Bool.right := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Bool.right := by decide
theorem left_alternative : LeftAlternative Odbas.Bool.right := by decide
theorem right_alternative : RightAlternative Odbas.Bool.right := by decide
theorem left_semimedial : LeftSemimedial Odbas.Bool.right := by decide
theorem right_semimedial : RightSemimedial Odbas.Bool.right := by decide
theorem medial : Medial Odbas.Bool.right := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.right := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.right := by decide
theorem right_divisible : RightDivisible Odbas.Bool.right := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.right := by decide
theorem right_zero : RightZero Odbas.Bool.right := by decide
theorem conservative : Conservative Odbas.Bool.right := by decide
theorem central : ¬ Central Odbas.Bool.right := by decide
theorem regular : Regular Odbas.Bool.right := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.right := by decide
theorem moufang : Moufang Odbas.Bool.right := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Bool.right :=
  by decide

theorem left_unital_not_unique : Binary.NotUnique.LeftUnital Odbas.Bool.right := by decide

theorem left_involutory : Binary.LeftInvolutory Odbas.Bool.right :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Bool.right :=
  by decide

end binary.bool.right
