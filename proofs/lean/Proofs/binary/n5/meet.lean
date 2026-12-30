import Odbas

/-! (N₅, ∧) -/

namespace binary.n5.meet
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Pentagon.meet := by decide
theorem closed : Closed Odbas.Pentagon.meet := by decide
theorem unital : Unital Odbas.Pentagon.meet := by decide
theorem left_unital : LeftUnital Odbas.Pentagon.meet := by decide
theorem right_unital : RightUnital Odbas.Pentagon.meet := by decide
theorem inversible : ¬ Inversible Odbas.Pentagon.meet := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Pentagon.meet := by decide
theorem right_inversible : ¬ RightInversible Odbas.Pentagon.meet := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Pentagon.meet := by decide
theorem regular : Regular Odbas.Pentagon.meet := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Pentagon.meet := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Pentagon.meet := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Pentagon.meet := by decide
theorem associative : Associative Odbas.Pentagon.meet := by decide
theorem flexible : Flexible Odbas.Pentagon.meet := by decide
theorem commutative : Commutative Odbas.Pentagon.meet := by decide
theorem centerless : ¬ Centerless Odbas.Pentagon.meet := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Pentagon.meet := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Pentagon.meet := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Pentagon.meet := by decide
theorem absorbant : Absorbant Odbas.Pentagon.meet := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Pentagon.meet := by decide
theorem right_absorbant : RightAbsorbant Odbas.Pentagon.meet := by decide
theorem idempotent : Idempotent Odbas.Pentagon.meet := by decide
theorem conservative : ¬ Conservative Odbas.Pentagon.meet := by decide
theorem unipotent : ¬ Unipotent Odbas.Pentagon.meet := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Pentagon.meet := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Pentagon.meet := by decide
theorem left_unar : ¬ LeftUnar Odbas.Pentagon.meet := by decide
theorem right_unar : ¬ RightUnar Odbas.Pentagon.meet := by decide
theorem left_zero : ¬ LeftZero Odbas.Pentagon.meet := by decide
theorem right_zero : ¬ RightZero Odbas.Pentagon.meet := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Pentagon.meet := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Pentagon.meet := by decide
theorem moufang : Moufang Odbas.Pentagon.meet := by decide
theorem left_alternative : LeftAlternative Odbas.Pentagon.meet := by decide
theorem right_alternative : RightAlternative Odbas.Pentagon.meet := by decide
theorem left_semimedial : LeftSemimedial Odbas.Pentagon.meet := by decide
theorem right_semimedial : RightSemimedial Odbas.Pentagon.meet := by decide
theorem medial : Medial Odbas.Pentagon.meet := by decide
theorem jordan_identity : JordanIdentity Odbas.Pentagon.meet := by decide
theorem central : ¬ Central Odbas.Pentagon.meet := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Pentagon.meet := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Pentagon.meet := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

end binary.n5.meet
