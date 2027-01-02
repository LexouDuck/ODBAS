import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝔹, ∨) -/

namespace binary.bool.or
open Odbas Odbas.Binary

theorem closed : Closed Bool.or := by decide
theorem unital : Unital Bool.or := by decide
theorem left_unital : LeftUnital Bool.or := by decide
theorem right_unital : RightUnital Bool.or := by decide
theorem inversible : ¬ Inversible Bool.or := by decide
theorem left_inversible : ¬ LeftInversible Bool.or := by decide
theorem right_inversible : ¬ RightInversible Bool.or := by decide
theorem weakly_inversible : ¬ WeaklyInversible Bool.or := by decide
theorem anticommutative : ¬ Anticommutative Bool.or := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Bool.or := by decide
theorem right_anticommutative : ¬ RightAnticommutative Bool.or := by decide
theorem left_cancellative : ¬ LeftCancellative Bool.or := by decide
theorem right_cancellative : ¬ RightCancellative Bool.or := by decide
theorem associative : Associative Bool.or := by decide
theorem flexible : Flexible Bool.or := by decide
theorem commutative : Commutative Bool.or := by decide
theorem absorbant : Absorbant Bool.or := by decide
theorem left_absorbant : LeftAbsorbant Bool.or := by decide
theorem right_absorbant : RightAbsorbant Bool.or := by decide
theorem idempotent : Idempotent Bool.or := by decide
theorem unipotent : ¬ Unipotent Bool.or := by decide
theorem left_zeropotent : ¬ LeftZeropotent Bool.or := by decide
theorem right_zeropotent : ¬ RightZeropotent Bool.or := by decide
theorem well_defined : WellDefined Bool.or := by decide
theorem left_unar : ¬ LeftUnar Bool.or := by decide
theorem right_unar : ¬ RightUnar Bool.or := by decide
theorem left_autodistributive : LeftAutodistributive Bool.or := by decide
theorem right_autodistributive : RightAutodistributive Bool.or := by decide
theorem left_alternative : LeftAlternative Bool.or := by decide
theorem right_alternative : RightAlternative Bool.or := by decide
theorem left_semimedial : LeftSemimedial Bool.or := by decide
theorem right_semimedial : RightSemimedial Bool.or := by decide
theorem medial : Medial Bool.or := by decide
theorem jordan_identity : JordanIdentity Bool.or := by decide
theorem left_divisible : ¬ LeftDivisible Bool.or := by decide
theorem right_divisible : ¬ RightDivisible Bool.or := by decide
theorem left_zero : ¬ LeftZero Bool.or := by decide
theorem right_zero : ¬ RightZero Bool.or := by decide
theorem conservative : Conservative Bool.or := by decide
theorem central : ¬ Central Bool.or := by decide
theorem regular : Regular Bool.or := by decide
theorem uniquely_regular : UniquelyRegular Bool.or := by decide
theorem moufang : Moufang Bool.or := by decide

theorem rigid : Binary.Rigid Bool.or :=
  by decide

end binary.bool.or
