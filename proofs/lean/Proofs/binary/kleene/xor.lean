import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Radicable

/-! (K₃, ⊻) -/

namespace binary.kleene.xor
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.xor := by decide
theorem closed : Closed Odbas.Kleene.xor := by decide
theorem unital : Unital Odbas.Kleene.xor := by decide
theorem left_unital : LeftUnital Odbas.Kleene.xor := by decide
theorem right_unital : RightUnital Odbas.Kleene.xor := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.xor := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.xor := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.xor := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.xor := by decide
theorem regular : Regular Odbas.Kleene.xor := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Kleene.xor := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.xor := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.xor := by decide
theorem associative : Associative Odbas.Kleene.xor := by decide
theorem flexible : Flexible Odbas.Kleene.xor := by decide
theorem commutative : Commutative Odbas.Kleene.xor := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.xor := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.xor := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.xor := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.xor := by decide
theorem absorbant : Absorbant Odbas.Kleene.xor := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.xor := by decide
theorem right_absorbant : RightAbsorbant Odbas.Kleene.xor := by decide
theorem idempotent : ¬ Idempotent Odbas.Kleene.xor := by decide
theorem conservative : ¬ Conservative Odbas.Kleene.xor := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.xor := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.xor := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.xor := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.xor := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.xor := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.xor := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.xor := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Kleene.xor := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Kleene.xor := by decide
theorem moufang : Moufang Odbas.Kleene.xor := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.xor := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.xor := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.xor := by decide
theorem right_semimedial : RightSemimedial Odbas.Kleene.xor := by decide
theorem medial : Medial Odbas.Kleene.xor := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.xor := by decide
theorem central : ¬ Central Odbas.Kleene.xor := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.xor := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.xor := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem torsion_free : ¬ Binary.TorsionFree Odbas.Kleene.xor :=
  by
  rintro ⟨e, n, h⟩
  cases e <;> first
    | exact absurd (n .T).1 (by decide)
    | exact absurd (n .F).1 (by decide)
    | exact absurd (h .F 1) (by decide)
    | exact absurd (h .T 1) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Kleene.xor :=
  fun h => absurd (h .T 1) (by decide)

end binary.kleene.xor
