import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, ??) -/

namespace binary.kleene.coalesce
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.coalesce := by decide
theorem closed : Closed Odbas.Kleene.coalesce := by decide
theorem unital : Unital Odbas.Kleene.coalesce := by decide
theorem left_unital : LeftUnital Odbas.Kleene.coalesce := by decide
theorem right_unital : RightUnital Odbas.Kleene.coalesce := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.coalesce := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.coalesce := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.coalesce := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.coalesce := by decide
theorem regular : Regular Odbas.Kleene.coalesce := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Kleene.coalesce := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.coalesce := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.coalesce := by decide
theorem associative : Associative Odbas.Kleene.coalesce := by decide
theorem flexible : Flexible Odbas.Kleene.coalesce := by decide
theorem commutative : ¬ Commutative Odbas.Kleene.coalesce := by decide
theorem centerless : Centerless Odbas.Kleene.coalesce := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.coalesce := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.coalesce := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.coalesce := by decide
theorem absorbant : ¬ Absorbant Odbas.Kleene.coalesce := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.coalesce := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Kleene.coalesce := by decide
theorem idempotent : Idempotent Odbas.Kleene.coalesce := by decide
theorem conservative : Conservative Odbas.Kleene.coalesce := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.coalesce := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.coalesce := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.coalesce := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.coalesce := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.coalesce := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.coalesce := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.coalesce := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.coalesce := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Kleene.coalesce := by decide
theorem moufang : Moufang Odbas.Kleene.coalesce := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.coalesce := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.coalesce := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.coalesce := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Kleene.coalesce := by decide
theorem medial : ¬ Medial Odbas.Kleene.coalesce := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.coalesce := by decide
theorem central : ¬ Central Odbas.Kleene.coalesce := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.coalesce := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.coalesce := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Kleene.coalesce := by decide

theorem left_regular : Binary.LeftRegular Odbas.Kleene.coalesce :=
  by decide

theorem rigid : ¬ Binary.Rigid Odbas.Kleene.coalesce :=
  Symmetries.not_rigid (fun x => match x with | .T => .F | .U => .U | .F => .T) (by decide) (by decide) (a := .T) (by decide)

end binary.kleene.coalesce
