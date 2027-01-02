import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝕋, ⋆) -/

namespace binary.trit.third
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.third := by decide
theorem closed : Closed Odbas.Trit.third := by decide
theorem unital : ¬ Unital Odbas.Trit.third := by decide
theorem left_unital : ¬ LeftUnital Odbas.Trit.third := by decide
theorem right_unital : ¬ RightUnital Odbas.Trit.third := by decide
theorem inversible : ¬ Inversible Odbas.Trit.third := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.third := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.third := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.third := by decide
theorem regular : Regular Odbas.Trit.third := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.third := by decide
theorem left_cancellative : LeftCancellative Odbas.Trit.third := by decide
theorem right_cancellative : RightCancellative Odbas.Trit.third := by decide
theorem associative : ¬ Associative Odbas.Trit.third := by decide
theorem flexible : Flexible Odbas.Trit.third := by decide
theorem commutative : Commutative Odbas.Trit.third := by decide
theorem centerless : ¬ Centerless Odbas.Trit.third := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.third := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.third := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.third := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.third := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.third := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Trit.third := by decide
theorem idempotent : Idempotent Odbas.Trit.third := by decide
theorem conservative : ¬ Conservative Odbas.Trit.third := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.third := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.third := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.third := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.third := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.third := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.third := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.third := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Trit.third := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Trit.third := by decide
theorem moufang : ¬ Moufang Odbas.Trit.third := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.third := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.third := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.third := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.third := by decide
theorem medial : Medial Odbas.Trit.third := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.third := by decide
theorem central : ¬ Central Odbas.Trit.third := by decide
theorem left_divisible : LeftDivisible Odbas.Trit.third := by decide
theorem right_divisible : RightDivisible Odbas.Trit.third := by decide

theorem left_involutory : Binary.LeftInvolutory Odbas.Trit.third :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Trit.third :=
  Symmetries.not_rigid (fun x => match x with | .«0» => .«0» | .«1» => .«2» | .«2» => .«1») (by decide) (by decide) (a := .«1») (by decide)

end binary.trit.third
