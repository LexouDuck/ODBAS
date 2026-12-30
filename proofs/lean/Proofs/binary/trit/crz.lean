import Odbas

/-! (𝕋, crz) -/

namespace binary.trit.crz
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.crz := by decide
theorem closed : Closed Odbas.Trit.crz := by decide
theorem unital : ¬ Unital Odbas.Trit.crz := by decide
theorem left_unital : ¬ LeftUnital Odbas.Trit.crz := by decide
theorem right_unital : ¬ RightUnital Odbas.Trit.crz := by decide
theorem inversible : ¬ Inversible Odbas.Trit.crz := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.crz := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.crz := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.crz := by decide
theorem regular : Regular Odbas.Trit.crz := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Trit.crz := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.crz := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.crz := by decide
theorem associative : ¬ Associative Odbas.Trit.crz := by decide
theorem flexible : ¬ Flexible Odbas.Trit.crz := by decide
theorem commutative : ¬ Commutative Odbas.Trit.crz := by decide
theorem centerless : ¬ Centerless Odbas.Trit.crz := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.crz := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.crz := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.crz := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.crz := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.crz := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Trit.crz := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.crz := by decide
theorem conservative : ¬ Conservative Odbas.Trit.crz := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.crz := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.crz := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.crz := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.crz := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.crz := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.crz := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.crz := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.crz := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.crz := by decide
theorem moufang : ¬ Moufang Odbas.Trit.crz := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.crz := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.crz := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Trit.crz := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Trit.crz := by decide
theorem medial : ¬ Medial Odbas.Trit.crz := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Trit.crz := by decide
theorem central : ¬ Central Odbas.Trit.crz := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.crz := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.crz := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Trit.crz := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Trit.crz :=
  fun h => absurd (h .«0» 0 1) (by decide)

-- Not proved here, though the rules may settle it: periodic, power-associative

end binary.trit.crz
