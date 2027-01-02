import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (𝔹, ⊽) -/

namespace binary.bool.nor
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.nor := by decide
theorem unital : ¬ Unital Odbas.Bool.nor := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.nor := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.nor := by decide
theorem inversible : ¬ Inversible Odbas.Bool.nor := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.nor := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.nor := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.nor := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.nor := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.nor := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.nor := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.nor := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Bool.nor := by decide
theorem associative : ¬ Associative Odbas.Bool.nor := by decide
theorem flexible : Flexible Odbas.Bool.nor := by decide
theorem commutative : Commutative Odbas.Bool.nor := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.nor := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.nor := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.nor := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.nor := by decide
theorem unipotent : ¬ Unipotent Odbas.Bool.nor := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.nor := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.nor := by decide
theorem well_defined : WellDefined Odbas.Bool.nor := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.nor := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.nor := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Bool.nor := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Bool.nor := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Bool.nor := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Bool.nor := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Bool.nor := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Bool.nor := by decide
theorem medial : ¬ Medial Odbas.Bool.nor := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Bool.nor := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Bool.nor := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.nor := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.nor := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.nor := by decide
theorem conservative : ¬ Conservative Odbas.Bool.nor := by decide
theorem central : ¬ Central Odbas.Bool.nor := by decide
theorem regular : ¬ Regular Odbas.Bool.nor := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.nor := by decide
theorem moufang : ¬ Moufang Odbas.Bool.nor := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Bool.nor :=
  fun h => absurd (h true 1 1) (by decide)

theorem functionally_complete : Binary.FunctionallyComplete Odbas.Bool.nor :=
  Terms.nor

theorem left_regular : ¬ Binary.LeftRegular Odbas.Bool.nor :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Bool.nor :=
  fun h => absurd (h true 2) (by decide)

theorem rigid : Binary.Rigid Odbas.Bool.nor :=
  by decide

end binary.bool.nor
