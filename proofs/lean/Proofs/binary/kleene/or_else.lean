import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, ||) -/

namespace binary.kleene.or_else
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.orElse := by decide
theorem closed : Closed Odbas.Kleene.orElse := by decide
theorem unital : Unital Odbas.Kleene.orElse := by decide
theorem left_unital : LeftUnital Odbas.Kleene.orElse := by decide
theorem right_unital : RightUnital Odbas.Kleene.orElse := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.orElse := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.orElse := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.orElse := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.orElse := by decide
theorem regular : Regular Odbas.Kleene.orElse := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Kleene.orElse := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.orElse := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.orElse := by decide
theorem associative : Associative Odbas.Kleene.orElse := by decide
theorem flexible : Flexible Odbas.Kleene.orElse := by decide
theorem commutative : ¬ Commutative Odbas.Kleene.orElse := by decide
theorem centerless : Centerless Odbas.Kleene.orElse := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.orElse := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.orElse := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.orElse := by decide
theorem absorbant : ¬ Absorbant Odbas.Kleene.orElse := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.orElse := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Kleene.orElse := by decide
theorem idempotent : Idempotent Odbas.Kleene.orElse := by decide
theorem conservative : Conservative Odbas.Kleene.orElse := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.orElse := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.orElse := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.orElse := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.orElse := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.orElse := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.orElse := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.orElse := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.orElse := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Kleene.orElse := by decide
theorem moufang : Moufang Odbas.Kleene.orElse := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.orElse := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.orElse := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.orElse := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Kleene.orElse := by decide
theorem medial : ¬ Medial Odbas.Kleene.orElse := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.orElse := by decide
theorem central : ¬ Central Odbas.Kleene.orElse := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.orElse := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.orElse := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Kleene.orElse := by decide

theorem left_regular : Binary.LeftRegular Odbas.Kleene.orElse :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Kleene.orElse :=
  Symmetries.not_rigid (fun x => match x with | .T => .U | .U => .T | .F => .F) (by decide) (by decide) (a := .T) (by decide)

end binary.kleene.or_else
