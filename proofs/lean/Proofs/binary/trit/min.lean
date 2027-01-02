import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝕋, min) -/

namespace binary.trit.min
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.min := by decide
theorem closed : Closed Odbas.Trit.min := by decide
theorem unital : Unital Odbas.Trit.min := by decide
theorem left_unital : LeftUnital Odbas.Trit.min := by decide
theorem right_unital : RightUnital Odbas.Trit.min := by decide
theorem inversible : ¬ Inversible Odbas.Trit.min := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.min := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.min := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.min := by decide
theorem regular : Regular Odbas.Trit.min := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.min := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.min := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.min := by decide
theorem associative : Associative Odbas.Trit.min := by decide
theorem flexible : Flexible Odbas.Trit.min := by decide
theorem commutative : Commutative Odbas.Trit.min := by decide
theorem centerless : ¬ Centerless Odbas.Trit.min := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.min := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.min := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.min := by decide
theorem absorbant : Absorbant Odbas.Trit.min := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Trit.min := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.min := by decide
theorem idempotent : Idempotent Odbas.Trit.min := by decide
theorem conservative : Conservative Odbas.Trit.min := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.min := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.min := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.min := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.min := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.min := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.min := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.min := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Trit.min := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Trit.min := by decide
theorem moufang : Moufang Odbas.Trit.min := by decide
theorem left_alternative : LeftAlternative Odbas.Trit.min := by decide
theorem right_alternative : RightAlternative Odbas.Trit.min := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.min := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.min := by decide
theorem medial : Medial Odbas.Trit.min := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.min := by decide
theorem central : ¬ Central Odbas.Trit.min := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.min := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.min := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.min :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.min a b) = Odbas.Trit.min (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.min
