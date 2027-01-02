import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, ∧) -/

namespace binary.kleene.and
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.and := by decide
theorem closed : Closed Odbas.Kleene.and := by decide
theorem unital : Unital Odbas.Kleene.and := by decide
theorem left_unital : LeftUnital Odbas.Kleene.and := by decide
theorem right_unital : RightUnital Odbas.Kleene.and := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.and := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.and := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.and := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.and := by decide
theorem regular : Regular Odbas.Kleene.and := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Kleene.and := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.and := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.and := by decide
theorem associative : Associative Odbas.Kleene.and := by decide
theorem flexible : Flexible Odbas.Kleene.and := by decide
theorem commutative : Commutative Odbas.Kleene.and := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.and := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.and := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.and := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.and := by decide
theorem absorbant : Absorbant Odbas.Kleene.and := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.and := by decide
theorem right_absorbant : RightAbsorbant Odbas.Kleene.and := by decide
theorem idempotent : Idempotent Odbas.Kleene.and := by decide
theorem conservative : Conservative Odbas.Kleene.and := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.and := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.and := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.and := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.and := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.and := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.and := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.and := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.and := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Kleene.and := by decide
theorem moufang : Moufang Odbas.Kleene.and := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.and := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.and := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.and := by decide
theorem right_semimedial : RightSemimedial Odbas.Kleene.and := by decide
theorem medial : Medial Odbas.Kleene.and := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.and := by decide
theorem central : ¬ Central Odbas.Kleene.and := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.and := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.and := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

/-- What the three elements become. -/
private def moved (x y z : Kleene) : Kleene → Kleene
  | .T => x
  | .U => y
  | .F => z

theorem rigid : Binary.Rigid Odbas.Kleene.and :=
  fun f _ b _ h => by
  have key : ∀ x y z : Kleene, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Kleene.and a b) = Odbas.Kleene.and (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .T) (f .U) (f .F) := funext fun a => by cases a <;> rfl
  have k := key (f .T) (f .U) (f .F)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.kleene.and
