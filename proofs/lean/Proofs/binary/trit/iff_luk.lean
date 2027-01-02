import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝕋, ⇔_Ł) -/

namespace binary.trit.iff_luk
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.iff := by decide
theorem closed : Closed Odbas.Trit.iff := by decide
theorem unital : Unital Odbas.Trit.iff := by decide
theorem left_unital : LeftUnital Odbas.Trit.iff := by decide
theorem right_unital : RightUnital Odbas.Trit.iff := by decide
theorem inversible : Inversible Odbas.Trit.iff := by decide
theorem left_inversible : LeftInversible Odbas.Trit.iff := by decide
theorem right_inversible : RightInversible Odbas.Trit.iff := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Trit.iff := by decide
theorem regular : Regular Odbas.Trit.iff := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.iff := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.iff := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.iff := by decide
theorem associative : ¬ Associative Odbas.Trit.iff := by decide
theorem flexible : Flexible Odbas.Trit.iff := by decide
theorem commutative : Commutative Odbas.Trit.iff := by decide
theorem centerless : ¬ Centerless Odbas.Trit.iff := by decide
theorem anticommutative : Anticommutative Odbas.Trit.iff := by decide
theorem left_anticommutative : LeftAnticommutative Odbas.Trit.iff := by decide
theorem right_anticommutative : RightAnticommutative Odbas.Trit.iff := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.iff := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.iff := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Trit.iff := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.iff := by decide
theorem conservative : ¬ Conservative Odbas.Trit.iff := by decide
theorem unipotent : Unipotent Odbas.Trit.iff := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.iff := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.iff := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.iff := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.iff := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.iff := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.iff := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.iff := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.iff := by decide
theorem moufang : ¬ Moufang Odbas.Trit.iff := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.iff := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.iff := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Trit.iff := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Trit.iff := by decide
theorem medial : ¬ Medial Odbas.Trit.iff := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.iff := by decide
theorem central : ¬ Central Odbas.Trit.iff := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.iff := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.iff := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.iff :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.iff a b) = Odbas.Trit.iff (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.iff_luk
