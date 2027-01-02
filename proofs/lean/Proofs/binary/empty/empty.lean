import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (∅, ∅) -/

namespace binary.empty.empty
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Empty.op := by decide
theorem unital : ¬ Unital Odbas.Empty.op := by decide
theorem left_unital : ¬ LeftUnital Odbas.Empty.op := by decide
theorem right_unital : ¬ RightUnital Odbas.Empty.op := by decide
theorem inversible : ¬ Inversible Odbas.Empty.op := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Empty.op := by decide
theorem right_inversible : ¬ RightInversible Odbas.Empty.op := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Empty.op := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Empty.op := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Empty.op := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Empty.op := by decide
theorem left_cancellative : LeftCancellative Odbas.Empty.op := by decide
theorem right_cancellative : RightCancellative Odbas.Empty.op := by decide
theorem associative : Associative Odbas.Empty.op := by decide
theorem flexible : Flexible Odbas.Empty.op := by decide
theorem commutative : Commutative Odbas.Empty.op := by decide
theorem absorbant : ¬ Absorbant Odbas.Empty.op := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Empty.op := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Empty.op := by decide
theorem idempotent : Idempotent Odbas.Empty.op := by decide
theorem unipotent : Unipotent Odbas.Empty.op := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Empty.op := by decide
theorem right_zeropotent : RightZeropotent Odbas.Empty.op := by decide
theorem well_defined : WellDefined Odbas.Empty.op := by decide
theorem left_unar : LeftUnar Odbas.Empty.op := by decide
theorem right_unar : RightUnar Odbas.Empty.op := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Empty.op := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Empty.op := by decide
theorem left_alternative : LeftAlternative Odbas.Empty.op := by decide
theorem right_alternative : RightAlternative Odbas.Empty.op := by decide
theorem left_semimedial : LeftSemimedial Odbas.Empty.op := by decide
theorem right_semimedial : RightSemimedial Odbas.Empty.op := by decide
theorem medial : Medial Odbas.Empty.op := by decide
theorem jordan_identity : JordanIdentity Odbas.Empty.op := by decide
theorem left_divisible : LeftDivisible Odbas.Empty.op := by decide
theorem right_divisible : RightDivisible Odbas.Empty.op := by decide
theorem left_zero : LeftZero Odbas.Empty.op := by decide
theorem right_zero : RightZero Odbas.Empty.op := by decide
theorem conservative : Conservative Odbas.Empty.op := by decide
theorem central : Central Odbas.Empty.op := by decide
theorem regular : Regular Odbas.Empty.op := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Empty.op := by decide
theorem power_associative : PowerAssociative Odbas.Empty.op := by decide
theorem moufang : Moufang Odbas.Empty.op := by decide

theorem left_involutory : Binary.LeftInvolutory Odbas.Empty.op :=
  nofun

theorem functionally_complete : Binary.FunctionallyComplete Odbas.Empty.op :=
  fun _ f => by
    have : f = fun x => x 0 := funext fun x => nomatch x 0
    rw [this]; exact .variable 0

theorem rigid : Binary.Rigid Odbas.Empty.op :=
  Symmetries.rigid_one

end binary.empty.empty
