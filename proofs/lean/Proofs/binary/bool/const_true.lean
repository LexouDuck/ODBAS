import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ⊤) -/

namespace binary.bool.const_true
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.constTrue := by decide
theorem unital : ¬ Unital Odbas.Bool.constTrue := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.constTrue := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.constTrue := by decide
theorem inversible : ¬ Inversible Odbas.Bool.constTrue := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.constTrue := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.constTrue := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.constTrue := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.constTrue := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.constTrue := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.constTrue := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.constTrue := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.constTrue := by decide
theorem associative : Associative Odbas.Bool.constTrue := by decide
theorem flexible : Flexible Odbas.Bool.constTrue := by decide
theorem commutative : Commutative Odbas.Bool.constTrue := by decide
theorem absorbant : Absorbant Odbas.Bool.constTrue := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Bool.constTrue := by decide
theorem right_absorbant : RightAbsorbant Odbas.Bool.constTrue := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.constTrue := by decide
theorem unipotent : Unipotent Odbas.Bool.constTrue := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Bool.constTrue := by decide
theorem right_zeropotent : RightZeropotent Odbas.Bool.constTrue := by decide
theorem well_defined : WellDefined Odbas.Bool.constTrue := by decide
theorem left_unar : LeftUnar Odbas.Bool.constTrue := by decide
theorem right_unar : RightUnar Odbas.Bool.constTrue := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Bool.constTrue := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Bool.constTrue := by decide
theorem left_alternative : LeftAlternative Odbas.Bool.constTrue := by decide
theorem right_alternative : RightAlternative Odbas.Bool.constTrue := by decide
theorem left_semimedial : LeftSemimedial Odbas.Bool.constTrue := by decide
theorem right_semimedial : RightSemimedial Odbas.Bool.constTrue := by decide
theorem medial : Medial Odbas.Bool.constTrue := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.constTrue := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.constTrue := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.constTrue := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.constTrue := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.constTrue := by decide
theorem conservative : ¬ Conservative Odbas.Bool.constTrue := by decide
theorem central : ¬ Central Odbas.Bool.constTrue := by decide
theorem regular : ¬ Regular Odbas.Bool.constTrue := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.constTrue := by decide
theorem power_associative : PowerAssociative Odbas.Bool.constTrue := by intros; grind
theorem moufang : Moufang Odbas.Bool.constTrue := by decide

theorem left_regular : Binary.LeftRegular Odbas.Bool.constTrue :=
  by decide

theorem rigid : Binary.Rigid Odbas.Bool.constTrue :=
  by decide

end binary.bool.const_true
