import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (𝕋, ⊕_Ł) -/

namespace binary.trit.or_luk
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.strongOr := by decide
theorem closed : Closed Odbas.Trit.strongOr := by decide
theorem unital : Unital Odbas.Trit.strongOr := by decide
theorem left_unital : LeftUnital Odbas.Trit.strongOr := by decide
theorem right_unital : RightUnital Odbas.Trit.strongOr := by decide
theorem inversible : ¬ Inversible Odbas.Trit.strongOr := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.strongOr := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.strongOr := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.strongOr := by decide
theorem regular : ¬ Regular Odbas.Trit.strongOr := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Trit.strongOr := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.strongOr := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.strongOr := by decide
theorem associative : Associative Odbas.Trit.strongOr := by decide
theorem flexible : Flexible Odbas.Trit.strongOr := by decide
theorem commutative : Commutative Odbas.Trit.strongOr := by decide
theorem centerless : ¬ Centerless Odbas.Trit.strongOr := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.strongOr := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.strongOr := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.strongOr := by decide
theorem absorbant : Absorbant Odbas.Trit.strongOr := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Trit.strongOr := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.strongOr := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.strongOr := by decide
theorem conservative : ¬ Conservative Odbas.Trit.strongOr := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.strongOr := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.strongOr := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.strongOr := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.strongOr := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.strongOr := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.strongOr := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.strongOr := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.strongOr := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.strongOr := by decide
theorem moufang : Moufang Odbas.Trit.strongOr := by decide
theorem left_alternative : LeftAlternative Odbas.Trit.strongOr := by decide
theorem right_alternative : RightAlternative Odbas.Trit.strongOr := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.strongOr := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.strongOr := by decide
theorem medial : Medial Odbas.Trit.strongOr := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.strongOr := by decide
theorem central : ¬ Central Odbas.Trit.strongOr := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.strongOr := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.strongOr := by decide

theorem torsion_free : Binary.TorsionFree Odbas.Trit.strongOr :=
  Repeats.conical (e := .«0») (by decide) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Trit.strongOr :=
  fun h => absurd (h .«1» 1) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.strongOr :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.strongOr a b) = Odbas.Trit.strongOr (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.or_luk
