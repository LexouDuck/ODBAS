import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, ⊗) -/

namespace binary.kleene.consensus
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.consensus := by decide
theorem closed : Closed Odbas.Kleene.consensus := by decide
theorem unital : ¬ Unital Odbas.Kleene.consensus := by decide
theorem left_unital : ¬ LeftUnital Odbas.Kleene.consensus := by decide
theorem right_unital : ¬ RightUnital Odbas.Kleene.consensus := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.consensus := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.consensus := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.consensus := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.consensus := by decide
theorem regular : Regular Odbas.Kleene.consensus := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Kleene.consensus := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.consensus := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.consensus := by decide
theorem associative : Associative Odbas.Kleene.consensus := by decide
theorem flexible : Flexible Odbas.Kleene.consensus := by decide
theorem commutative : Commutative Odbas.Kleene.consensus := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.consensus := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.consensus := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.consensus := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.consensus := by decide
theorem absorbant : Absorbant Odbas.Kleene.consensus := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.consensus := by decide
theorem right_absorbant : RightAbsorbant Odbas.Kleene.consensus := by decide
theorem idempotent : Idempotent Odbas.Kleene.consensus := by decide
theorem conservative : ¬ Conservative Odbas.Kleene.consensus := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.consensus := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.consensus := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.consensus := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.consensus := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.consensus := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.consensus := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.consensus := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.consensus := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Kleene.consensus := by decide
theorem moufang : Moufang Odbas.Kleene.consensus := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.consensus := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.consensus := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.consensus := by decide
theorem right_semimedial : RightSemimedial Odbas.Kleene.consensus := by decide
theorem medial : Medial Odbas.Kleene.consensus := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.consensus := by decide
theorem central : ¬ Central Odbas.Kleene.consensus := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.consensus := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.consensus := by decide

theorem rigid : ¬ Binary.Rigid Odbas.Kleene.consensus :=
  Symmetries.not_rigid (fun x => match x with | .T => .F | .U => .U | .F => .T) (by decide) (by decide) (a := .T) (by decide)

end binary.kleene.consensus
