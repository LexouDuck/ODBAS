import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries
import Odbas.Terms

/-! (𝔹, ⊣) -/

namespace binary.bool.left
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.left := by decide
theorem unital : ¬ Unital Odbas.Bool.left := by decide
theorem left_unital : ¬ LeftUnital Odbas.Bool.left := by decide
theorem right_unital : ¬ RightUnital Odbas.Bool.left := by decide
theorem inversible : ¬ Inversible Odbas.Bool.left := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Bool.left := by decide
theorem right_inversible : ¬ RightInversible Odbas.Bool.left := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Bool.left := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Bool.left := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Bool.left := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Bool.left := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Bool.left := by decide
theorem right_cancellative : RightCancellative Odbas.Bool.left := by decide
theorem associative : Associative Odbas.Bool.left := by decide
theorem flexible : Flexible Odbas.Bool.left := by decide
theorem commutative : ¬ Commutative Odbas.Bool.left := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.left := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Bool.left := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.left := by decide
theorem idempotent : Idempotent Odbas.Bool.left := by decide
theorem unipotent : ¬ Unipotent Odbas.Bool.left := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.left := by decide
theorem right_zeropotent : RightZeropotent Odbas.Bool.left := by decide
theorem well_defined : WellDefined Odbas.Bool.left := by decide
theorem left_unar : LeftUnar Odbas.Bool.left := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.left := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Bool.left := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Bool.left := by decide
theorem left_alternative : LeftAlternative Odbas.Bool.left := by decide
theorem right_alternative : RightAlternative Odbas.Bool.left := by decide
theorem left_semimedial : LeftSemimedial Odbas.Bool.left := by decide
theorem right_semimedial : RightSemimedial Odbas.Bool.left := by decide
theorem medial : Medial Odbas.Bool.left := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.left := by decide
theorem left_divisible : LeftDivisible Odbas.Bool.left := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Bool.left := by decide
theorem left_zero : LeftZero Odbas.Bool.left := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.left := by decide
theorem conservative : Conservative Odbas.Bool.left := by decide
theorem central : ¬ Central Odbas.Bool.left := by decide
theorem regular : Regular Odbas.Bool.left := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Bool.left := by decide
theorem moufang : Moufang Odbas.Bool.left := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Bool.left :=
  by decide

theorem right_unital_not_unique : Binary.NotUnique.RightUnital Odbas.Bool.left := by decide

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Bool.left :=
  Terms.not_complete_of (z := false) (b := true) rfl (by decide)

theorem rigid : ¬ Binary.Rigid Odbas.Bool.left :=
  by decide

end binary.bool.left
