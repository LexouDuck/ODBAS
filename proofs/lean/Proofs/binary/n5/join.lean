import Odbas

/-! (N₅, ∨) -/

namespace binary.n5.join
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Pentagon.join := by decide
theorem closed : Closed Odbas.Pentagon.join := by decide
theorem unital : Unital Odbas.Pentagon.join := by decide
theorem left_unital : LeftUnital Odbas.Pentagon.join := by decide
theorem right_unital : RightUnital Odbas.Pentagon.join := by decide
theorem inversible : ¬ Inversible Odbas.Pentagon.join := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Pentagon.join := by decide
theorem right_inversible : ¬ RightInversible Odbas.Pentagon.join := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Pentagon.join := by decide
theorem regular : Regular Odbas.Pentagon.join := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Pentagon.join := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Pentagon.join := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Pentagon.join := by decide
theorem associative : Associative Odbas.Pentagon.join := by decide
theorem flexible : Flexible Odbas.Pentagon.join := by decide
theorem commutative : Commutative Odbas.Pentagon.join := by decide
theorem centerless : ¬ Centerless Odbas.Pentagon.join := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Pentagon.join := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Pentagon.join := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Pentagon.join := by decide
theorem absorbant : Absorbant Odbas.Pentagon.join := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Pentagon.join := by decide
theorem right_absorbant : RightAbsorbant Odbas.Pentagon.join := by decide
theorem idempotent : Idempotent Odbas.Pentagon.join := by decide
theorem conservative : ¬ Conservative Odbas.Pentagon.join := by decide
theorem unipotent : ¬ Unipotent Odbas.Pentagon.join := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Pentagon.join := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Pentagon.join := by decide
theorem left_unar : ¬ LeftUnar Odbas.Pentagon.join := by decide
theorem right_unar : ¬ RightUnar Odbas.Pentagon.join := by decide
theorem left_zero : ¬ LeftZero Odbas.Pentagon.join := by decide
theorem right_zero : ¬ RightZero Odbas.Pentagon.join := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Pentagon.join := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Pentagon.join := by decide
theorem moufang : Moufang Odbas.Pentagon.join := by decide
theorem left_alternative : LeftAlternative Odbas.Pentagon.join := by decide
theorem right_alternative : RightAlternative Odbas.Pentagon.join := by decide
theorem left_semimedial : LeftSemimedial Odbas.Pentagon.join := by decide
theorem right_semimedial : RightSemimedial Odbas.Pentagon.join := by decide
theorem medial : Medial Odbas.Pentagon.join := by decide
theorem jordan_identity : JordanIdentity Odbas.Pentagon.join := by decide
theorem central : ¬ Central Odbas.Pentagon.join := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Pentagon.join := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Pentagon.join := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

end binary.n5.join
