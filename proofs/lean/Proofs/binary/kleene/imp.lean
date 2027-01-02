import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Radicable

/-! (K₃, ⇒) -/

namespace binary.kleene.imp
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.imp := by decide
theorem closed : Closed Odbas.Kleene.imp := by decide
theorem unital : ¬ Unital Odbas.Kleene.imp := by decide
theorem left_unital : LeftUnital Odbas.Kleene.imp := by decide
theorem right_unital : ¬ RightUnital Odbas.Kleene.imp := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.imp := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.imp := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.imp := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.imp := by decide
theorem regular : Regular Odbas.Kleene.imp := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Kleene.imp := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.imp := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.imp := by decide
theorem associative : ¬ Associative Odbas.Kleene.imp := by decide
theorem flexible : ¬ Flexible Odbas.Kleene.imp := by decide
theorem commutative : ¬ Commutative Odbas.Kleene.imp := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.imp := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.imp := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.imp := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.imp := by decide
theorem absorbant : ¬ Absorbant Odbas.Kleene.imp := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Kleene.imp := by decide
theorem right_absorbant : RightAbsorbant Odbas.Kleene.imp := by decide
theorem idempotent : ¬ Idempotent Odbas.Kleene.imp := by decide
theorem conservative : ¬ Conservative Odbas.Kleene.imp := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.imp := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.imp := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.imp := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.imp := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.imp := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.imp := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.imp := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Kleene.imp := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Kleene.imp := by decide
theorem moufang : ¬ Moufang Odbas.Kleene.imp := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Kleene.imp := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Kleene.imp := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Kleene.imp := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Kleene.imp := by decide
theorem medial : ¬ Medial Odbas.Kleene.imp := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Kleene.imp := by decide
theorem central : ¬ Central Odbas.Kleene.imp := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.imp := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.imp := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Kleene.imp :=
  by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Kleene.imp :=
  fun h => absurd (h .F 0 1) (by decide)

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem left_regular : ¬ Binary.LeftRegular Odbas.Kleene.imp :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Kleene.imp :=
  fun h => absurd (h .F 1) (by decide)

end binary.kleene.imp
