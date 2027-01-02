import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries
import Odbas.Towers

/-! (V₄, ·) -/

namespace binary.klein.op
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Klein.op := by decide
theorem closed : Closed Odbas.Klein.op := by decide
theorem unital : Unital Odbas.Klein.op := by decide
theorem left_unital : LeftUnital Odbas.Klein.op := by decide
theorem right_unital : RightUnital Odbas.Klein.op := by decide
theorem inversible : Inversible Odbas.Klein.op := by decide
theorem left_inversible : LeftInversible Odbas.Klein.op := by decide
theorem right_inversible : RightInversible Odbas.Klein.op := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Klein.op := by decide
theorem regular : Regular Odbas.Klein.op := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Klein.op := by decide
theorem left_cancellative : LeftCancellative Odbas.Klein.op := by decide
theorem right_cancellative : RightCancellative Odbas.Klein.op := by decide
theorem associative : Associative Odbas.Klein.op := by decide
theorem flexible : Flexible Odbas.Klein.op := by decide
theorem commutative : Commutative Odbas.Klein.op := by decide
theorem centerless : ¬ Centerless Odbas.Klein.op := by decide
theorem anticommutative : Anticommutative Odbas.Klein.op := by decide
theorem left_anticommutative : LeftAnticommutative Odbas.Klein.op := by decide
theorem right_anticommutative : RightAnticommutative Odbas.Klein.op := by decide
theorem absorbant : ¬ Absorbant Odbas.Klein.op := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Klein.op := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Klein.op := by decide
theorem idempotent : ¬ Idempotent Odbas.Klein.op := by decide
theorem conservative : ¬ Conservative Odbas.Klein.op := by decide
theorem unipotent : Unipotent Odbas.Klein.op := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Klein.op := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Klein.op := by decide
theorem left_unar : ¬ LeftUnar Odbas.Klein.op := by decide
theorem right_unar : ¬ RightUnar Odbas.Klein.op := by decide
theorem left_zero : ¬ LeftZero Odbas.Klein.op := by decide
theorem right_zero : ¬ RightZero Odbas.Klein.op := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Klein.op := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Klein.op := by decide
theorem moufang : Moufang Odbas.Klein.op := by decide
theorem left_alternative : LeftAlternative Odbas.Klein.op := by decide
theorem right_alternative : RightAlternative Odbas.Klein.op := by decide
theorem left_semimedial : LeftSemimedial Odbas.Klein.op := by decide
theorem right_semimedial : RightSemimedial Odbas.Klein.op := by decide
theorem medial : Medial Odbas.Klein.op := by decide
theorem jordan_identity : JordanIdentity Odbas.Klein.op := by decide
theorem central : ¬ Central Odbas.Klein.op := by decide
theorem left_divisible : LeftDivisible Odbas.Klein.op := by decide
theorem right_divisible : RightDivisible Odbas.Klein.op := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem simple : ¬ Binary.Simple Odbas.Klein.op :=
  Towers.not_simple_of (e := .e) (a := .a) (b := .b) (N := fun x => x = .e ∨ x = .a) (by decide) (by decide) (.inr rfl) (by decide) (by decide)

theorem rigid : ¬ Binary.Rigid Odbas.Klein.op :=
  Symmetries.not_rigid (fun x => match x with | .e => .e | .a => .a | .b => .c | .c => .b) (by decide) (by decide) (a := .b) (by decide)

end binary.klein.op
