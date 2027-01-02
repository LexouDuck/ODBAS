import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (𝔹, ⊼) -/

namespace binary.bool.nand
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.nand := by decide
theorem unital : ¬ Unital Odbas.Bool.nand := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.nand := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.nand := by decide
theorem inversible : ¬ Inversible Odbas.Bool.nand := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.nand := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.nand := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.nand := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.nand := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.nand := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.nand := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.nand := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.nand := by decide
theorem associative : ¬ Associative Odbas.Bool.nand := by decide
theorem flexible : Flexible Odbas.Bool.nand := by decide
theorem commutative : Commutative Odbas.Bool.nand := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.nand := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.nand := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.nand := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.nand := by decide
theorem unipotent : ¬ Unipotent Odbas.Bool.nand := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.nand := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.nand := by decide
theorem well_defined : WellDefined Odbas.Bool.nand := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.nand := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.nand := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Bool.nand := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Bool.nand := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.nand := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.nand := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Bool.nand := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Bool.nand := by decide
theorem medial : ¬ Medial Odbas.Bool.nand := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Bool.nand := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.nand := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.nand := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.nand := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.nand := by decide
theorem conservative : ¬ Conservative Odbas.Bool.nand := by decide
theorem central : ¬ Central Odbas.Bool.nand := by decide
theorem regular : ¬ Regular Odbas.Bool.nand := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.nand := by decide
theorem moufang : ¬ Moufang Odbas.Bool.nand := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.nand :=
  fun h => absurd (h true 1 1) (by decide)

theorem functionally_complete : Binary.FunctionallyComplete Odbas.Bool.nand :=
  Terms.nand

theorem left_regular : ¬ Binary.LeftRegular Odbas.Bool.nand :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Bool.nand :=
  fun h => absurd (h false 2) (by decide)

theorem rigid : Binary.Rigid Odbas.Bool.nand :=
  by decide

end binary.bool.nand
