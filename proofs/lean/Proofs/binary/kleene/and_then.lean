import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, &&) -/

namespace binary.kleene.and_then
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.andThen := by decide
theorem closed : Closed Odbas.Kleene.andThen := by decide
theorem unital : Unital Odbas.Kleene.andThen := by decide
theorem left_unital : LeftUnital Odbas.Kleene.andThen := by decide
theorem right_unital : RightUnital Odbas.Kleene.andThen := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.andThen := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.andThen := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.andThen := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.andThen := by decide
theorem regular : Regular Odbas.Kleene.andThen := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Kleene.andThen := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.andThen := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.andThen := by decide
theorem associative : Associative Odbas.Kleene.andThen := by decide
theorem flexible : Flexible Odbas.Kleene.andThen := by decide
theorem commutative : ¬ Commutative Odbas.Kleene.andThen := by decide
theorem centerless : Centerless Odbas.Kleene.andThen := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.andThen := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.andThen := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.andThen := by decide
theorem absorbant : ¬ Absorbant Odbas.Kleene.andThen := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.andThen := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Kleene.andThen := by decide
theorem idempotent : Idempotent Odbas.Kleene.andThen := by decide
theorem conservative : Conservative Odbas.Kleene.andThen := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.andThen := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.andThen := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.andThen := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.andThen := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.andThen := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.andThen := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.andThen := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.andThen := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Kleene.andThen := by decide
theorem moufang : Moufang Odbas.Kleene.andThen := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.andThen := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.andThen := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.andThen := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Kleene.andThen := by decide
theorem medial : ¬ Medial Odbas.Kleene.andThen := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.andThen := by decide
theorem central : ¬ Central Odbas.Kleene.andThen := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.andThen := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.andThen := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Kleene.andThen := by decide

theorem left_regular : Binary.LeftRegular Odbas.Kleene.andThen :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Kleene.andThen :=
  Symmetries.not_rigid (fun x => match x with | .T => .T | .U => .F | .F => .U) (by decide) (by decide) (a := .U) (by decide)

end binary.kleene.and_then
