import Odbas

/-! (𝕋, max) -/

namespace binary.trit.max
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.max := by decide
theorem closed : Closed Odbas.Trit.max := by decide
theorem unital : Unital Odbas.Trit.max := by decide
theorem left_unital : LeftUnital Odbas.Trit.max := by decide
theorem right_unital : RightUnital Odbas.Trit.max := by decide
theorem inversible : ¬ Inversible Odbas.Trit.max := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.max := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.max := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.max := by decide
theorem regular : Regular Odbas.Trit.max := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.max := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.max := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.max := by decide
theorem associative : Associative Odbas.Trit.max := by decide
theorem flexible : Flexible Odbas.Trit.max := by decide
theorem commutative : Commutative Odbas.Trit.max := by decide
theorem centerless : ¬ Centerless Odbas.Trit.max := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.max := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.max := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.max := by decide
theorem absorbant : Absorbant Odbas.Trit.max := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Trit.max := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.max := by decide
theorem idempotent : Idempotent Odbas.Trit.max := by decide
theorem conservative : Conservative Odbas.Trit.max := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.max := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.max := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.max := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.max := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.max := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.max := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.max := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Trit.max := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Trit.max := by decide
theorem moufang : Moufang Odbas.Trit.max := by decide
theorem left_alternative : LeftAlternative Odbas.Trit.max := by decide
theorem right_alternative : RightAlternative Odbas.Trit.max := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.max := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.max := by decide
theorem medial : Medial Odbas.Trit.max := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.max := by decide
theorem central : ¬ Central Odbas.Trit.max := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.max := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.max := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

end binary.trit.max
