import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (K₃, ⊼) -/

namespace binary.kleene.nand
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Kleene.nand := by decide
theorem closed : Closed Odbas.Kleene.nand := by decide
theorem unital : ¬ Unital Odbas.Kleene.nand := by decide
theorem left_unital : ¬ LeftUnital Odbas.Kleene.nand := by decide
theorem right_unital : ¬ RightUnital Odbas.Kleene.nand := by decide
theorem inversible : ¬ Inversible Odbas.Kleene.nand := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Kleene.nand := by decide
theorem right_inversible : ¬ RightInversible Odbas.Kleene.nand := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Kleene.nand := by decide
theorem regular : ¬ Regular Odbas.Kleene.nand := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Kleene.nand := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Kleene.nand := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Kleene.nand := by decide
theorem associative : ¬ Associative Odbas.Kleene.nand := by decide
theorem flexible : Flexible Odbas.Kleene.nand := by decide
theorem commutative : Commutative Odbas.Kleene.nand := by decide
theorem centerless : ¬ Centerless Odbas.Kleene.nand := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.nand := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Kleene.nand := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Kleene.nand := by decide
theorem absorbant : ¬ Absorbant Odbas.Kleene.nand := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Kleene.nand := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Kleene.nand := by decide
theorem idempotent : ¬ Idempotent Odbas.Kleene.nand := by decide
theorem conservative : ¬ Conservative Odbas.Kleene.nand := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.nand := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Kleene.nand := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Kleene.nand := by decide
theorem left_unar : ¬ LeftUnar Odbas.Kleene.nand := by decide
theorem right_unar : ¬ RightUnar Odbas.Kleene.nand := by decide
theorem left_zero : ¬ LeftZero Odbas.Kleene.nand := by decide
theorem right_zero : ¬ RightZero Odbas.Kleene.nand := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Kleene.nand := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Kleene.nand := by decide
theorem moufang : ¬ Moufang Odbas.Kleene.nand := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Kleene.nand := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Kleene.nand := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Kleene.nand := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Kleene.nand := by decide
theorem medial : ¬ Medial Odbas.Kleene.nand := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Kleene.nand := by decide
theorem central : ¬ Central Odbas.Kleene.nand := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Kleene.nand := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Kleene.nand := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Kleene.nand :=
  fun h => absurd (h .T 1 1) (by decide)

-- Not proved here, though the rules may settle it: periodic, power-associative

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Kleene.nand :=
  Terms.not_complete_of (z := .U) (b := .T) rfl (by decide)

theorem left_regular : ¬ Binary.LeftRegular Odbas.Kleene.nand :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Kleene.nand :=
  fun h => absurd (h .F 2) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Kleene) : Kleene → Kleene
  | .T => x
  | .U => y
  | .F => z

theorem rigid : Binary.Rigid Odbas.Kleene.nand :=
  fun f _ b _ h => by
  have key : ∀ x y z : Kleene, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Kleene.nand a b) = Odbas.Kleene.nand (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .T) (f .U) (f .F) := funext fun a => by cases a <;> rfl
  have k := key (f .T) (f .U) (f .F)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.kleene.nand
