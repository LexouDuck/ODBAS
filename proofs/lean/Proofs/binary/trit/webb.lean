import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Radicable
import Odbas.Terms

/-! (𝕋, webb) -/

namespace binary.trit.webb
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.webb := by decide
theorem closed : Closed Odbas.Trit.webb := by decide
theorem unital : ¬ Unital Odbas.Trit.webb := by decide
theorem left_unital : ¬ LeftUnital Odbas.Trit.webb := by decide
theorem right_unital : ¬ RightUnital Odbas.Trit.webb := by decide
theorem inversible : ¬ Inversible Odbas.Trit.webb := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.webb := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.webb := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.webb := by decide
theorem regular : ¬ Regular Odbas.Trit.webb := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Trit.webb := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.webb := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.webb := by decide
theorem associative : ¬ Associative Odbas.Trit.webb := by decide
theorem flexible : Flexible Odbas.Trit.webb := by decide
theorem commutative : Commutative Odbas.Trit.webb := by decide
theorem centerless : ¬ Centerless Odbas.Trit.webb := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.webb := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.webb := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.webb := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.webb := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.webb := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Trit.webb := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.webb := by decide
theorem conservative : ¬ Conservative Odbas.Trit.webb := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.webb := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.webb := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.webb := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.webb := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.webb := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.webb := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.webb := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.webb := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.webb := by decide
theorem moufang : ¬ Moufang Odbas.Trit.webb := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.webb := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.webb := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Trit.webb := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Trit.webb := by decide
theorem medial : ¬ Medial Odbas.Trit.webb := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Trit.webb := by decide
theorem central : ¬ Central Odbas.Trit.webb := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.webb := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.webb := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Trit.webb :=
  fun h => absurd (h .«0» 1 1) (by decide)

theorem functionally_complete : Binary.FunctionallyComplete Odbas.Trit.webb :=
  Terms.webb

theorem left_regular : ¬ Binary.LeftRegular Odbas.Trit.webb :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Trit.webb :=
  fun h => absurd (h .«1» 2) (by decide)

end binary.trit.webb
