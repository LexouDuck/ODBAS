import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Radicable
import Odbas.Towers

/-! (𝕋, +) -/

namespace binary.trit.add
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.add := by decide
theorem closed : Closed Odbas.Trit.add := by decide
theorem unital : Unital Odbas.Trit.add := by decide
theorem left_unital : LeftUnital Odbas.Trit.add := by decide
theorem right_unital : RightUnital Odbas.Trit.add := by decide
theorem inversible : Inversible Odbas.Trit.add := by decide
theorem left_inversible : LeftInversible Odbas.Trit.add := by decide
theorem right_inversible : RightInversible Odbas.Trit.add := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Trit.add := by decide
theorem regular : Regular Odbas.Trit.add := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.add := by decide
theorem left_cancellative : LeftCancellative Odbas.Trit.add := by decide
theorem right_cancellative : RightCancellative Odbas.Trit.add := by decide
theorem associative : Associative Odbas.Trit.add := by decide
theorem flexible : Flexible Odbas.Trit.add := by decide
theorem commutative : Commutative Odbas.Trit.add := by decide
theorem centerless : ¬ Centerless Odbas.Trit.add := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.add := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.add := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.add := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.add := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.add := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Trit.add := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.add := by decide
theorem conservative : ¬ Conservative Odbas.Trit.add := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.add := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.add := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.add := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.add := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.add := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.add := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.add := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.add := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.add := by decide
theorem moufang : Moufang Odbas.Trit.add := by decide
theorem left_alternative : LeftAlternative Odbas.Trit.add := by decide
theorem right_alternative : RightAlternative Odbas.Trit.add := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.add := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.add := by decide
theorem medial : Medial Odbas.Trit.add := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.add := by decide
theorem central : ¬ Central Odbas.Trit.add := by decide
theorem left_divisible : LeftDivisible Odbas.Trit.add := by decide
theorem right_divisible : RightDivisible Odbas.Trit.add := by decide

theorem periodic : Binary.Periodic Odbas.Trit.add :=
  ⟨.«0», by decide, fun a => ⟨2, by cases a <;> rfl⟩⟩

theorem simple : Binary.Simple Odbas.Trit.add :=
  ⟨by decide, .«0», by decide, ⟨.«1», by decide⟩, fun N ⟨o, m, _, _⟩ => by
    by_cases h : N .«1»
    · exact .inr fun a => by cases a; exacts [o, h, m _ _ h h]
    · exact .inl fun a k => by cases a; exacts [rfl, (h k).elim, (h (m _ _ k k)).elim]⟩

theorem radicable : ¬ Binary.Radicable Odbas.Trit.add :=
  fun h => absurd (h .«1» 2) (by decide)

end binary.trit.add
