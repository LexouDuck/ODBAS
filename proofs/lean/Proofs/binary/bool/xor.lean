import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries
import Odbas.Towers

/-! (𝔹, ⊻) -/

namespace binary.bool.xor
open Odbas Odbas.Binary

theorem closed : Closed Bool.xor := by decide
theorem unital : Unital Bool.xor := by decide
theorem left_unital : LeftUnital Bool.xor := by decide
theorem right_unital : RightUnital Bool.xor := by decide
theorem inversible : Inversible Bool.xor := by decide
theorem left_inversible : LeftInversible Bool.xor := by decide
theorem right_inversible : RightInversible Bool.xor := by decide
theorem weakly_inversible : WeaklyInversible Bool.xor := by decide
theorem anticommutative : Anticommutative Bool.xor := by decide
theorem left_anticommutative : LeftAnticommutative Bool.xor := by decide
theorem right_anticommutative : RightAnticommutative Bool.xor := by decide
theorem left_cancellative : LeftCancellative Bool.xor := by decide
theorem right_cancellative : RightCancellative Bool.xor := by decide
theorem associative : Associative Bool.xor := by decide
theorem flexible : Flexible Bool.xor := by decide
theorem commutative : Commutative Bool.xor := by decide
theorem absorbant : ¬ Absorbant Bool.xor := by decide
theorem left_absorbant : ¬ LeftAbsorbant Bool.xor := by decide
theorem right_absorbant : ¬ RightAbsorbant Bool.xor := by decide
theorem idempotent : ¬ Idempotent Bool.xor := by decide
theorem unipotent : Unipotent Bool.xor := by decide
theorem left_zeropotent : ¬ LeftZeropotent Bool.xor := by decide
theorem right_zeropotent : ¬ RightZeropotent Bool.xor := by decide
theorem well_defined : WellDefined Bool.xor := by decide
theorem left_unar : ¬ LeftUnar Bool.xor := by decide
theorem right_unar : ¬ RightUnar Bool.xor := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Bool.xor := by decide
theorem right_autodistributive : ¬ RightAutodistributive Bool.xor := by decide
theorem left_alternative : LeftAlternative Bool.xor := by decide
theorem right_alternative : RightAlternative Bool.xor := by decide
theorem left_semimedial : LeftSemimedial Bool.xor := by decide
theorem right_semimedial : RightSemimedial Bool.xor := by decide
theorem medial : Medial Bool.xor := by decide
theorem jordan_identity : JordanIdentity Bool.xor := by decide
theorem left_divisible : LeftDivisible Bool.xor := by decide
theorem right_divisible : RightDivisible Bool.xor := by decide
theorem left_zero : ¬ LeftZero Bool.xor := by decide
theorem right_zero : ¬ RightZero Bool.xor := by decide
theorem conservative : ¬ Conservative Bool.xor := by decide
theorem central : ¬ Central Bool.xor := by decide
theorem regular : Regular Bool.xor := by decide
theorem uniquely_regular : UniquelyRegular Bool.xor := by decide
theorem moufang : Moufang Bool.xor := by decide

theorem simple : Binary.Simple Bool.xor :=
  ⟨by decide, false, by decide, ⟨true, by decide⟩, fun N ⟨o, m, _, _⟩ => by
    by_cases h : N true
    · exact .inr fun a => by cases a; exacts [o, h]
    · exact .inl fun a k => by cases a; exacts [rfl, (h k).elim]⟩

theorem rigid : Binary.Rigid Bool.xor :=
  by decide

end binary.bool.xor
