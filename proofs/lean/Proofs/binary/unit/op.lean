import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries
import Odbas.Towers

/-! ({∗}, ·) -/

namespace binary.unit.op
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Unit.op := by decide
theorem unital : Unital Odbas.Unit.op := by decide
theorem left_unital : LeftUnital Odbas.Unit.op := by decide
theorem right_unital : RightUnital Odbas.Unit.op := by decide
theorem inversible : Inversible Odbas.Unit.op := by decide
theorem left_inversible : LeftInversible Odbas.Unit.op := by decide
theorem right_inversible : RightInversible Odbas.Unit.op := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Unit.op := by decide
theorem anticommutative : Anticommutative Odbas.Unit.op := by decide
theorem left_anticommutative : LeftAnticommutative Odbas.Unit.op := by decide
theorem right_anticommutative : RightAnticommutative Odbas.Unit.op := by decide
theorem left_cancellative : LeftCancellative Odbas.Unit.op := by decide
theorem right_cancellative : RightCancellative Odbas.Unit.op := by decide
theorem associative : Associative Odbas.Unit.op := by decide
theorem flexible : Flexible Odbas.Unit.op := by decide
theorem commutative : Commutative Odbas.Unit.op := by decide
theorem absorbant : Absorbant Odbas.Unit.op := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Unit.op := by decide
theorem right_absorbant : RightAbsorbant Odbas.Unit.op := by decide
theorem idempotent : Idempotent Odbas.Unit.op := by decide
theorem unipotent : Unipotent Odbas.Unit.op := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Unit.op := by decide
theorem right_zeropotent : RightZeropotent Odbas.Unit.op := by decide
theorem well_defined : WellDefined Odbas.Unit.op := by decide
theorem left_unar : LeftUnar Odbas.Unit.op := by decide
theorem right_unar : RightUnar Odbas.Unit.op := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Unit.op := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Unit.op := by decide
theorem left_alternative : LeftAlternative Odbas.Unit.op := by decide
theorem right_alternative : RightAlternative Odbas.Unit.op := by decide
theorem left_semimedial : LeftSemimedial Odbas.Unit.op := by decide
theorem right_semimedial : RightSemimedial Odbas.Unit.op := by decide
theorem medial : Medial Odbas.Unit.op := by decide
theorem jordan_identity : JordanIdentity Odbas.Unit.op := by decide
theorem left_divisible : LeftDivisible Odbas.Unit.op := by decide
theorem right_divisible : RightDivisible Odbas.Unit.op := by decide
theorem left_zero : LeftZero Odbas.Unit.op := by decide
theorem right_zero : RightZero Odbas.Unit.op := by decide
theorem conservative : Conservative Odbas.Unit.op := by decide
theorem central : Central Odbas.Unit.op := by decide
theorem regular : Regular Odbas.Unit.op := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Unit.op := by decide
theorem power_associative : PowerAssociative Odbas.Unit.op := by intros; grind
theorem moufang : Moufang Odbas.Unit.op := by decide

theorem centerless : Binary.Centerless Odbas.Unit.op := by decide

theorem functionally_complete : Binary.FunctionallyComplete Odbas.Unit.op :=
  fun _ f => by
    have : f = fun x => x 0 := funext fun _ => rfl
    rw [this]; exact .variable 0

theorem simple : ¬ Binary.Simple Odbas.Unit.op :=
  Towers.not_simple_one

theorem rigid : Binary.Rigid Odbas.Unit.op :=
  Symmetries.rigid_one

end binary.unit.op
