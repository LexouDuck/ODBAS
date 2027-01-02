import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝕋, −) -/

namespace binary.trit.sub
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.sub := by decide
theorem closed : Closed Odbas.Trit.sub := by decide
theorem unital : ¬ Unital Odbas.Trit.sub := by decide
theorem left_unital : ¬ LeftUnital Odbas.Trit.sub := by decide
theorem right_unital : RightUnital Odbas.Trit.sub := by decide
theorem inversible : ¬ Inversible Odbas.Trit.sub := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.sub := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.sub := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Trit.sub := by decide
theorem regular : Regular Odbas.Trit.sub := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.sub := by decide
theorem left_cancellative : LeftCancellative Odbas.Trit.sub := by decide
theorem right_cancellative : RightCancellative Odbas.Trit.sub := by decide
theorem associative : ¬ Associative Odbas.Trit.sub := by decide
theorem flexible : ¬ Flexible Odbas.Trit.sub := by decide
theorem commutative : ¬ Commutative Odbas.Trit.sub := by decide
theorem centerless : ¬ Centerless Odbas.Trit.sub := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.sub := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.sub := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.sub := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.sub := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.sub := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Trit.sub := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.sub := by decide
theorem conservative : ¬ Conservative Odbas.Trit.sub := by decide
theorem unipotent : Unipotent Odbas.Trit.sub := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.sub := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.sub := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.sub := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.sub := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.sub := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.sub := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.sub := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.sub := by decide
theorem moufang : ¬ Moufang Odbas.Trit.sub := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.sub := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.sub := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.sub := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.sub := by decide
theorem medial : Medial Odbas.Trit.sub := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.sub := by decide
theorem central : ¬ Central Odbas.Trit.sub := by decide
theorem left_divisible : LeftDivisible Odbas.Trit.sub := by decide
theorem right_divisible : RightDivisible Odbas.Trit.sub := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Trit.sub :=
  fun h => absurd (h .«1» 0 1) (by decide)

theorem left_involutory : Binary.LeftInvolutory Odbas.Trit.sub :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Trit.sub :=
  Symmetries.not_rigid (fun x => match x with | .«0» => .«0» | .«1» => .«2» | .«2» => .«1») (by decide) (by decide) (a := .«1») (by decide)

end binary.trit.sub
