import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries

/-! (𝕋, carry) -/

namespace binary.trit.carry
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.carry := by decide
theorem closed : Closed Odbas.Trit.carry := by decide
theorem unital : ¬ Unital Odbas.Trit.carry := by decide
theorem left_unital : ¬ LeftUnital Odbas.Trit.carry := by decide
theorem right_unital : ¬ RightUnital Odbas.Trit.carry := by decide
theorem inversible : ¬ Inversible Odbas.Trit.carry := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.carry := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.carry := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.carry := by decide
theorem regular : ¬ Regular Odbas.Trit.carry := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Trit.carry := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.carry := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.carry := by decide
theorem associative : ¬ Associative Odbas.Trit.carry := by decide
theorem flexible : Flexible Odbas.Trit.carry := by decide
theorem commutative : Commutative Odbas.Trit.carry := by decide
theorem centerless : ¬ Centerless Odbas.Trit.carry := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.carry := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.carry := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.carry := by decide
theorem absorbant : Absorbant Odbas.Trit.carry := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Trit.carry := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.carry := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.carry := by decide
theorem conservative : ¬ Conservative Odbas.Trit.carry := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.carry := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.carry := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.carry := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.carry := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.carry := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.carry := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.carry := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.carry := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.carry := by decide
theorem moufang : ¬ Moufang Odbas.Trit.carry := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.carry := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.carry := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.carry := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.carry := by decide
theorem medial : Medial Odbas.Trit.carry := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Trit.carry := by decide
theorem central : ¬ Central Odbas.Trit.carry := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.carry := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.carry := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Trit.carry :=
  fun h => absurd (h .«2» 1 1) (by decide)

theorem left_regular : ¬ Binary.LeftRegular Odbas.Trit.carry :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Trit.carry :=
  fun h => absurd (h .«2» 1) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.carry :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.carry a b) = Odbas.Trit.carry (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.carry
