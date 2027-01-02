import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ⊥) -/

namespace binary.bool.const_false
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.constFalse := by decide
theorem unital : ¬ Unital Odbas.Bool.constFalse := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.constFalse := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.constFalse := by decide
theorem inversible : ¬ Inversible Odbas.Bool.constFalse := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.constFalse := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.constFalse := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.constFalse := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.constFalse := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.constFalse := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.constFalse := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.constFalse := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.constFalse := by decide
theorem associative : Associative Odbas.Bool.constFalse := by decide
theorem flexible : Flexible Odbas.Bool.constFalse := by decide
theorem commutative : Commutative Odbas.Bool.constFalse := by decide
theorem absorbant : Absorbant Odbas.Bool.constFalse := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Bool.constFalse := by decide
theorem right_absorbant : RightAbsorbant Odbas.Bool.constFalse := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.constFalse := by decide
theorem unipotent : Unipotent Odbas.Bool.constFalse := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Bool.constFalse := by decide
theorem right_zeropotent : RightZeropotent Odbas.Bool.constFalse := by decide
theorem well_defined : WellDefined Odbas.Bool.constFalse := by decide
theorem left_unar : LeftUnar Odbas.Bool.constFalse := by decide
theorem right_unar : RightUnar Odbas.Bool.constFalse := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Bool.constFalse := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Bool.constFalse := by decide
theorem left_alternative : LeftAlternative Odbas.Bool.constFalse := by decide
theorem right_alternative : RightAlternative Odbas.Bool.constFalse := by decide
theorem left_semimedial : LeftSemimedial Odbas.Bool.constFalse := by decide
theorem right_semimedial : RightSemimedial Odbas.Bool.constFalse := by decide
theorem medial : Medial Odbas.Bool.constFalse := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.constFalse := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.constFalse := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.constFalse := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.constFalse := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.constFalse := by decide
theorem conservative : ¬ Conservative Odbas.Bool.constFalse := by decide
theorem central : ¬ Central Odbas.Bool.constFalse := by decide
theorem regular : ¬ Regular Odbas.Bool.constFalse := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.constFalse := by decide
theorem power_associative : PowerAssociative Odbas.Bool.constFalse := by intros; grind
theorem moufang : Moufang Odbas.Bool.constFalse := by decide

theorem left_regular : Binary.LeftRegular Odbas.Bool.constFalse :=
  by decide

theorem rigid : Binary.Rigid Odbas.Bool.constFalse :=
  by decide

end binary.bool.const_false
