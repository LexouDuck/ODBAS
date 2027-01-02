import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝕋, max) -/

namespace binary.trit.max
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.max := by decide
theorem closed : Closed Odbas.Trit.max := by decide
theorem unital : Unital Odbas.Trit.max := by decide
theorem left_unital : LeftUnital Odbas.Trit.max := by decide
theorem right_unital : RightUnital Odbas.Trit.max := by decide
theorem inversible : ¬ Inversible Odbas.Trit.max := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.max := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.max := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.max := by decide
theorem regular : Regular Odbas.Trit.max := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.max := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.max := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.max := by decide
theorem associative : Associative Odbas.Trit.max := by decide
theorem flexible : Flexible Odbas.Trit.max := by decide
theorem commutative : Commutative Odbas.Trit.max := by decide
theorem centerless : ¬ Centerless Odbas.Trit.max := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.max := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.max := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.max := by decide
theorem absorbant : Absorbant Odbas.Trit.max := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Trit.max := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.max := by decide
theorem idempotent : Idempotent Odbas.Trit.max := by decide
theorem conservative : Conservative Odbas.Trit.max := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.max := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.max := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.max := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.max := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.max := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.max := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.max := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Trit.max := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Trit.max := by decide
theorem moufang : Moufang Odbas.Trit.max := by decide
theorem left_alternative : LeftAlternative Odbas.Trit.max := by decide
theorem right_alternative : RightAlternative Odbas.Trit.max := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.max := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.max := by decide
theorem medial : Medial Odbas.Trit.max := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.max := by decide
theorem central : ¬ Central Odbas.Trit.max := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.max := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.max := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.max :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.max a b) = Odbas.Trit.max (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.max
