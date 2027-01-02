import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (M₃, ∧) -/

namespace binary.m3.meet
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Diamond.meet := by decide
theorem closed : Closed Odbas.Diamond.meet := by decide
theorem unital : Unital Odbas.Diamond.meet := by decide
theorem left_unital : LeftUnital Odbas.Diamond.meet := by decide
theorem right_unital : RightUnital Odbas.Diamond.meet := by decide
theorem inversible : ¬ Inversible Odbas.Diamond.meet := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Diamond.meet := by decide
theorem right_inversible : ¬ RightInversible Odbas.Diamond.meet := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Diamond.meet := by decide
theorem regular : Regular Odbas.Diamond.meet := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Diamond.meet := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Diamond.meet := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Diamond.meet := by decide
theorem associative : Associative Odbas.Diamond.meet := by decide
theorem flexible : Flexible Odbas.Diamond.meet := by decide
theorem commutative : Commutative Odbas.Diamond.meet := by decide
theorem centerless : ¬ Centerless Odbas.Diamond.meet := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Diamond.meet := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Diamond.meet := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Diamond.meet := by decide
theorem absorbant : Absorbant Odbas.Diamond.meet := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Diamond.meet := by decide
theorem right_absorbant : RightAbsorbant Odbas.Diamond.meet := by decide
theorem idempotent : Idempotent Odbas.Diamond.meet := by decide
theorem conservative : ¬ Conservative Odbas.Diamond.meet := by decide
theorem unipotent : ¬ Unipotent Odbas.Diamond.meet := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Diamond.meet := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Diamond.meet := by decide
theorem left_unar : ¬ LeftUnar Odbas.Diamond.meet := by decide
theorem right_unar : ¬ RightUnar Odbas.Diamond.meet := by decide
theorem left_zero : ¬ LeftZero Odbas.Diamond.meet := by decide
theorem right_zero : ¬ RightZero Odbas.Diamond.meet := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Diamond.meet := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Diamond.meet := by decide
theorem moufang : Moufang Odbas.Diamond.meet := by decide
theorem left_alternative : LeftAlternative Odbas.Diamond.meet := by decide
theorem right_alternative : RightAlternative Odbas.Diamond.meet := by decide
theorem left_semimedial : LeftSemimedial Odbas.Diamond.meet := by decide
theorem right_semimedial : RightSemimedial Odbas.Diamond.meet := by decide
theorem medial : Medial Odbas.Diamond.meet := by decide
theorem jordan_identity : JordanIdentity Odbas.Diamond.meet := by decide
theorem central : ¬ Central Odbas.Diamond.meet := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Diamond.meet := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Diamond.meet := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem rigid : ¬ Binary.Rigid Odbas.Diamond.meet :=
  Symmetries.not_rigid (fun x => match x with | .«0» => .«0» | .a => .a | .b => .c | .c => .b | .«1» => .«1») (by decide) (by decide) (a := .b) (by decide)

end binary.m3.meet
