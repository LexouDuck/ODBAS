import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ∧) -/

namespace binary.bool.and
open Odbas Odbas.Binary

theorem closed : Closed Bool.and := by decide
theorem unital : Unital Bool.and := by decide
theorem left_unital : LeftUnital Bool.and := by decide
theorem right_unital : RightUnital Bool.and := by decide
theorem inversible : ¬ Inversible Bool.and := by decide
theorem left_inversible : ¬ LeftInversible Bool.and := by decide
theorem right_inversible : ¬ RightInversible Bool.and := by decide
theorem weakly_inversible : ¬ WeaklyInversible Bool.and := by decide
theorem anticommutative : ¬ Anticommutative Bool.and := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Bool.and := by decide
theorem right_anticommutative : ¬ RightAnticommutative Bool.and := by decide
theorem left_cancellative : ¬ LeftCancellative Bool.and := by decide
theorem right_cancellative : ¬ RightCancellative Bool.and := by decide
theorem associative : Associative Bool.and := by decide
theorem flexible : Flexible Bool.and := by decide
theorem commutative : Commutative Bool.and := by decide
theorem absorbant : Absorbant Bool.and := by decide
theorem left_absorbant : LeftAbsorbant Bool.and := by decide
theorem right_absorbant : RightAbsorbant Bool.and := by decide
theorem idempotent : Idempotent Bool.and := by decide
theorem unipotent : ¬ Unipotent Bool.and := by decide
theorem left_zeropotent : ¬ LeftZeropotent Bool.and := by decide
theorem right_zeropotent : ¬ RightZeropotent Bool.and := by decide
theorem well_defined : WellDefined Bool.and := by decide
theorem left_unar : ¬ LeftUnar Bool.and := by decide
theorem right_unar : ¬ RightUnar Bool.and := by decide
theorem left_autodistributive : LeftAutodistributive Bool.and := by decide
theorem right_autodistributive : RightAutodistributive Bool.and := by decide
theorem left_alternative : LeftAlternative Bool.and := by decide
theorem right_alternative : RightAlternative Bool.and := by decide
theorem left_semimedial : LeftSemimedial Bool.and := by decide
theorem right_semimedial : RightSemimedial Bool.and := by decide
theorem medial : Medial Bool.and := by decide
theorem jordan_identity : JordanIdentity Bool.and := by decide
theorem left_divisible : ¬ LeftDivisible Bool.and := by decide
theorem right_divisible : ¬ RightDivisible Bool.and := by decide
theorem left_zero : ¬ LeftZero Bool.and := by decide
theorem right_zero : ¬ RightZero Bool.and := by decide
theorem conservative : Conservative Bool.and := by decide
theorem central : ¬ Central Bool.and := by decide
theorem regular : Regular Bool.and := by decide
theorem uniquely_regular : UniquelyRegular Bool.and := by decide
theorem moufang : Moufang Bool.and := by decide

theorem rigid : Binary.Rigid Bool.and :=
  by decide

end binary.bool.and
