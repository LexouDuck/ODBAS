import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (K₃, ∨) -/

namespace binary.kleene.or
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.or := by decide
theorem closed : Closed Odbas.Kleene.or := by decide
theorem unital : Unital Odbas.Kleene.or := by decide
theorem left_unital : LeftUnital Odbas.Kleene.or := by decide
theorem right_unital : RightUnital Odbas.Kleene.or := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.or := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.or := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.or := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.or := by decide
theorem regular : Regular Odbas.Kleene.or := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Kleene.or := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.or := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.or := by decide
theorem associative : Associative Odbas.Kleene.or := by decide
theorem flexible : Flexible Odbas.Kleene.or := by decide
theorem commutative : Commutative Odbas.Kleene.or := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.or := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.or := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.or := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.or := by decide
theorem absorbant : Absorbant Odbas.Kleene.or := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Kleene.or := by decide
theorem right_absorbant : RightAbsorbant Odbas.Kleene.or := by decide
theorem idempotent : Idempotent Odbas.Kleene.or := by decide
theorem conservative : Conservative Odbas.Kleene.or := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.or := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.or := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.or := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.or := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.or := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.or := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.or := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Kleene.or := by decide
theorem right_autodistributive : RightAutodistributive Odbas.Kleene.or := by decide
theorem moufang : Moufang Odbas.Kleene.or := by decide
theorem left_alternative : LeftAlternative Odbas.Kleene.or := by decide
theorem right_alternative : RightAlternative Odbas.Kleene.or := by decide
theorem left_semimedial : LeftSemimedial Odbas.Kleene.or := by decide
theorem right_semimedial : RightSemimedial Odbas.Kleene.or := by decide
theorem medial : Medial Odbas.Kleene.or := by decide
theorem jordan_identity : JordanIdentity Odbas.Kleene.or := by decide
theorem central : ¬ Central Odbas.Kleene.or := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.or := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.or := by decide

-- Not proved here, though the rules may settle it: periodic, power-associative

/-- What the three elements become. -/
private def moved (x y z : Kleene) : Kleene → Kleene
  | .T => x
  | .U => y
  | .F => z

theorem rigid : Binary.Rigid Odbas.Kleene.or :=
  fun f _ b _ h => by
  have key : ∀ x y z : Kleene, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Kleene.or a b) = Odbas.Kleene.or (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .T) (f .U) (f .F) := funext fun a => by cases a <;> rfl
  have k := key (f .T) (f .U) (f .F)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.kleene.or
