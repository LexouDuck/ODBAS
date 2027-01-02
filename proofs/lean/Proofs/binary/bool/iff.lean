import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries
import Odbas.Towers

/-! (𝔹, ⇔) -/

namespace binary.bool.iff
open Odbas Odbas.Binary

theorem closed : Closed Odbas.Bool.iff := by decide
theorem unital : Unital Odbas.Bool.iff := by decide
theorem left_unital : LeftUnital Odbas.Bool.iff := by decide
theorem right_unital : RightUnital Odbas.Bool.iff := by decide
theorem inversible : Inversible Odbas.Bool.iff := by decide
theorem left_inversible : LeftInversible Odbas.Bool.iff := by decide
theorem right_inversible : RightInversible Odbas.Bool.iff := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Bool.iff := by decide
theorem anticommutative : Anticommutative Odbas.Bool.iff := by decide
theorem left_anticommutative : LeftAnticommutative Odbas.Bool.iff := by decide
theorem right_anticommutative : RightAnticommutative Odbas.Bool.iff := by decide
theorem left_cancellative : LeftCancellative Odbas.Bool.iff := by decide
theorem right_cancellative : RightCancellative Odbas.Bool.iff := by decide
theorem associative : Associative Odbas.Bool.iff := by decide
theorem flexible : Flexible Odbas.Bool.iff := by decide
theorem commutative : Commutative Odbas.Bool.iff := by decide
theorem absorbant : ¬ Absorbant Odbas.Bool.iff := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Bool.iff := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Bool.iff := by decide
theorem idempotent : ¬ Idempotent Odbas.Bool.iff := by decide
theorem unipotent : Unipotent Odbas.Bool.iff := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Bool.iff := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Bool.iff := by decide
theorem well_defined : WellDefined Odbas.Bool.iff := by decide
theorem left_unar : ¬ LeftUnar Odbas.Bool.iff := by decide
theorem right_unar : ¬ RightUnar Odbas.Bool.iff := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Bool.iff := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Bool.iff := by decide
theorem left_alternative : LeftAlternative Odbas.Bool.iff := by decide
theorem right_alternative : RightAlternative Odbas.Bool.iff := by decide
theorem left_semimedial : LeftSemimedial Odbas.Bool.iff := by decide
theorem right_semimedial : RightSemimedial Odbas.Bool.iff := by decide
theorem medial : Medial Odbas.Bool.iff := by decide
theorem jordan_identity : JordanIdentity Odbas.Bool.iff := by decide
theorem left_divisible : LeftDivisible Odbas.Bool.iff := by decide
theorem right_divisible : RightDivisible Odbas.Bool.iff := by decide
theorem left_zero : ¬ LeftZero Odbas.Bool.iff := by decide
theorem right_zero : ¬ RightZero Odbas.Bool.iff := by decide
theorem conservative : ¬ Conservative Odbas.Bool.iff := by decide
theorem central : ¬ Central Odbas.Bool.iff := by decide
theorem regular : Regular Odbas.Bool.iff := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Bool.iff := by decide
theorem moufang : Moufang Odbas.Bool.iff := by decide

theorem simple : Binary.Simple Odbas.Bool.iff :=
  ⟨by decide, true, by decide, ⟨false, by decide⟩, fun N ⟨o, m, _, _⟩ => by
    by_cases h : N false
    · exact .inr fun a => by cases a; exacts [h, o]
    · exact .inl fun a k => by cases a; exacts [(h k).elim, rfl]⟩

theorem rigid : Binary.Rigid Odbas.Bool.iff :=
  by decide

end binary.bool.iff
