import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (K₃, ⊽) -/

namespace binary.kleene.nor
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.nor := by decide
theorem closed : Closed Odbas.Kleene.nor := by decide
theorem unital : ¬ Unital Odbas.Kleene.nor := by decide
theorem left_unital : ¬ LeftUnital Odbas.Kleene.nor := by decide
theorem right_unital : ¬ RightUnital Odbas.Kleene.nor := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.nor := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.nor := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.nor := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.nor := by decide
theorem regular : ¬ Regular Odbas.Kleene.nor := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Kleene.nor := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.nor := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.nor := by decide
theorem associative : ¬ Associative Odbas.Kleene.nor := by decide
theorem flexible : Flexible Odbas.Kleene.nor := by decide
theorem commutative : Commutative Odbas.Kleene.nor := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.nor := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.nor := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.nor := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.nor := by decide
theorem absorbant : ¬ Absorbant Odbas.Kleene.nor := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Kleene.nor := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Kleene.nor := by decide
theorem idempotent : ¬ Idempotent Odbas.Kleene.nor := by decide
theorem conservative : ¬ Conservative Odbas.Kleene.nor := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.nor := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.nor := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.nor := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.nor := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.nor := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.nor := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.nor := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Kleene.nor := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Kleene.nor := by decide
theorem moufang : ¬ Moufang Odbas.Kleene.nor := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Kleene.nor := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Kleene.nor := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Kleene.nor := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Kleene.nor := by decide
theorem medial : ¬ Medial Odbas.Kleene.nor := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Kleene.nor := by decide
theorem central : ¬ Central Odbas.Kleene.nor := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.nor := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.nor := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Kleene.nor :=
  fun h => absurd (h .F 1 1) (by decide)

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Kleene.nor :=
  Terms.not_complete_of (z := .U) (b := .T) rfl (by decide)

theorem left_regular : ¬ Binary.LeftRegular Odbas.Kleene.nor :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Kleene.nor :=
  fun h => absurd (h .T 2) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Kleene) : Kleene → Kleene
  | .T => x
  | .U => y
  | .F => z

theorem rigid : Binary.Rigid Odbas.Kleene.nor :=
  fun f _ b _ h => by
  have key : ∀ x y z : Kleene, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Kleene.nor a b) = Odbas.Kleene.nor (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .T) (f .U) (f .F) := funext fun a => by cases a <;> rfl
  have k := key (f .T) (f .U) (f .F)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.kleene.nor
