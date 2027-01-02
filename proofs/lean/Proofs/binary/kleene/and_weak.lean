import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, ∧_w) -/

namespace binary.kleene.and_weak
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.andWeak := by decide
theorem closed : Closed Odbas.Kleene.andWeak := by decide
theorem unital : Unital Odbas.Kleene.andWeak := by decide
theorem left_unital : LeftUnital Odbas.Kleene.andWeak := by decide
theorem right_unital : RightUnital Odbas.Kleene.andWeak := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.andWeak := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.andWeak := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.andWeak := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.andWeak := by decide
theorem regular : Regular Odbas.Kleene.andWeak := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Kleene.andWeak := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.andWeak := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.andWeak := by decide
theorem associative : Associative Odbas.Kleene.andWeak := by decide
theorem flexible : Flexible Odbas.Kleene.andWeak := by decide
theorem commutative : Commutative Odbas.Kleene.andWeak := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.andWeak := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.andWeak := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.andWeak := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.andWeak := by decide
theorem absorbant : Absorbant Odbas.Kleene.andWeak := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.andWeak := by decide
theorem right_absorbant : RightAbsorbant Odbas.Kleene.andWeak := by decide
theorem idempotent : Idempotent Odbas.Kleene.andWeak := by decide
theorem conservative : Conservative Odbas.Kleene.andWeak := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.andWeak := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.andWeak := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.andWeak := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.andWeak := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.andWeak := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.andWeak := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.andWeak := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.andWeak := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Kleene.andWeak := by decide
theorem moufang : Moufang Odbas.Kleene.andWeak := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.andWeak := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.andWeak := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.andWeak := by decide
theorem right_semimedial : RightSemimedial Odbas.Kleene.andWeak := by decide
theorem medial : Medial Odbas.Kleene.andWeak := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.andWeak := by decide
theorem central : ¬ Central Odbas.Kleene.andWeak := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.andWeak := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.andWeak := by decide

/-- What the three elements become. -/
private def moved (x y z : Kleene) : Kleene → Kleene
  | .T => x
  | .U => y
  | .F => z

theorem rigid : Binary.Rigid Odbas.Kleene.andWeak :=
  fun f _ b _ h => by
  have key : ∀ x y z : Kleene, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Kleene.andWeak a b) = Odbas.Kleene.andWeak (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .T) (f .U) (f .F) := funext fun a => by cases a <;> rfl
  have k := key (f .T) (f .U) (f .F)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.kleene.and_weak
