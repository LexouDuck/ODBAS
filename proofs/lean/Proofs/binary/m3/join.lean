import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (M₃, ∨) -/

namespace binary.m3.join
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Diamond.join := by decide
theorem closed : Closed Odbas.Diamond.join := by decide
theorem unital : Unital Odbas.Diamond.join := by decide
theorem left_unital : LeftUnital Odbas.Diamond.join := by decide
theorem right_unital : RightUnital Odbas.Diamond.join := by decide
theorem inversible : ¬ Inversible Odbas.Diamond.join := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Diamond.join := by decide
theorem right_inversible : ¬ RightInversible Odbas.Diamond.join := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Diamond.join := by decide
theorem regular : Regular Odbas.Diamond.join := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Diamond.join := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Diamond.join := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Diamond.join := by decide
theorem associative : Associative Odbas.Diamond.join := by decide
theorem flexible : Flexible Odbas.Diamond.join := by decide
theorem commutative : Commutative Odbas.Diamond.join := by decide
theorem centerless : ¬ Centerless Odbas.Diamond.join := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Diamond.join := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Diamond.join := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Diamond.join := by decide
theorem absorbant : Absorbant Odbas.Diamond.join := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Diamond.join := by decide
theorem right_absorbant : RightAbsorbant Odbas.Diamond.join := by decide
theorem idempotent : Idempotent Odbas.Diamond.join := by decide
theorem conservative : ¬ Conservative Odbas.Diamond.join := by decide
theorem unipotent : ¬ Unipotent Odbas.Diamond.join := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Diamond.join := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Diamond.join := by decide
theorem left_unar : ¬ LeftUnar Odbas.Diamond.join := by decide
theorem right_unar : ¬ RightUnar Odbas.Diamond.join := by decide
theorem left_zero : ¬ LeftZero Odbas.Diamond.join := by decide
theorem right_zero : ¬ RightZero Odbas.Diamond.join := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Diamond.join := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Diamond.join := by decide
theorem moufang : Moufang Odbas.Diamond.join := by decide
theorem left_alternative : LeftAlternative Odbas.Diamond.join := by decide
theorem right_alternative : RightAlternative Odbas.Diamond.join := by decide
theorem left_semimedial : LeftSemimedial Odbas.Diamond.join := by decide
theorem right_semimedial : RightSemimedial Odbas.Diamond.join := by decide
theorem medial : Medial Odbas.Diamond.join := by decide
theorem jordan_identity : JordanIdentity Odbas.Diamond.join := by decide
theorem central : ¬ Central Odbas.Diamond.join := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Diamond.join := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Diamond.join := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem rigid : ¬ Binary.Rigid Odbas.Diamond.join :=
  Symmetries.not_rigid (fun x => match x with | .«0» => .«0» | .a => .a | .b => .c | .c => .b | .«1» => .«1») (by decide) (by decide) (a := .b) (by decide)

end binary.m3.join
