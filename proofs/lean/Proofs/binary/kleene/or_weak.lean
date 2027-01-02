import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, ∨_w) -/

namespace binary.kleene.or_weak
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.orWeak := by decide
theorem closed : Closed Odbas.Kleene.orWeak := by decide
theorem unital : Unital Odbas.Kleene.orWeak := by decide
theorem left_unital : LeftUnital Odbas.Kleene.orWeak := by decide
theorem right_unital : RightUnital Odbas.Kleene.orWeak := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.orWeak := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.orWeak := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.orWeak := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.orWeak := by decide
theorem regular : Regular Odbas.Kleene.orWeak := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Kleene.orWeak := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.orWeak := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.orWeak := by decide
theorem associative : Associative Odbas.Kleene.orWeak := by decide
theorem flexible : Flexible Odbas.Kleene.orWeak := by decide
theorem commutative : Commutative Odbas.Kleene.orWeak := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.orWeak := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.orWeak := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.orWeak := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.orWeak := by decide
theorem absorbant : Absorbant Odbas.Kleene.orWeak := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.orWeak := by decide
theorem right_absorbant : RightAbsorbant Odbas.Kleene.orWeak := by decide
theorem idempotent : Idempotent Odbas.Kleene.orWeak := by decide
theorem conservative : Conservative Odbas.Kleene.orWeak := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.orWeak := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.orWeak := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.orWeak := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.orWeak := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.orWeak := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.orWeak := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.orWeak := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.orWeak := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Kleene.orWeak := by decide
theorem moufang : Moufang Odbas.Kleene.orWeak := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.orWeak := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.orWeak := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.orWeak := by decide
theorem right_semimedial : RightSemimedial Odbas.Kleene.orWeak := by decide
theorem medial : Medial Odbas.Kleene.orWeak := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.orWeak := by decide
theorem central : ¬ Central Odbas.Kleene.orWeak := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.orWeak := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.orWeak := by decide

/-- What the three elements become. -/
private def moved (x y z : Kleene) : Kleene → Kleene
  | .T => x
  | .U => y
  | .F => z

theorem rigid : Binary.Rigid Odbas.Kleene.orWeak :=
  fun f _ b _ h => by
  have key : ∀ x y z : Kleene, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Kleene.orWeak a b) = Odbas.Kleene.orWeak (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .T) (f .U) (f .F) := funext fun a => by cases a <;> rfl
  have k := key (f .T) (f .U) (f .F)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.kleene.or_weak
