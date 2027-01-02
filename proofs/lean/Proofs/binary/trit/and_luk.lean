import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (𝕋, ⊗_Ł) -/

namespace binary.trit.and_luk
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.strongAnd := by decide
theorem closed : Closed Odbas.Trit.strongAnd := by decide
theorem unital : Unital Odbas.Trit.strongAnd := by decide
theorem left_unital : LeftUnital Odbas.Trit.strongAnd := by decide
theorem right_unital : RightUnital Odbas.Trit.strongAnd := by decide
theorem inversible : ¬ Inversible Odbas.Trit.strongAnd := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.strongAnd := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.strongAnd := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.strongAnd := by decide
theorem regular : ¬ Regular Odbas.Trit.strongAnd := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Trit.strongAnd := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.strongAnd := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.strongAnd := by decide
theorem associative : Associative Odbas.Trit.strongAnd := by decide
theorem flexible : Flexible Odbas.Trit.strongAnd := by decide
theorem commutative : Commutative Odbas.Trit.strongAnd := by decide
theorem centerless : ¬ Centerless Odbas.Trit.strongAnd := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.strongAnd := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.strongAnd := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.strongAnd := by decide
theorem absorbant : Absorbant Odbas.Trit.strongAnd := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Trit.strongAnd := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.strongAnd := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.strongAnd := by decide
theorem conservative : ¬ Conservative Odbas.Trit.strongAnd := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.strongAnd := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.strongAnd := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.strongAnd := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.strongAnd := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.strongAnd := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.strongAnd := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.strongAnd := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.strongAnd := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.strongAnd := by decide
theorem moufang : Moufang Odbas.Trit.strongAnd := by decide
theorem left_alternative : LeftAlternative Odbas.Trit.strongAnd := by decide
theorem right_alternative : RightAlternative Odbas.Trit.strongAnd := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.strongAnd := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.strongAnd := by decide
theorem medial : Medial Odbas.Trit.strongAnd := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.strongAnd := by decide
theorem central : ¬ Central Odbas.Trit.strongAnd := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.strongAnd := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.strongAnd := by decide

theorem torsion_free : Binary.TorsionFree Odbas.Trit.strongAnd :=
  Repeats.conical (e := .«2») (by decide) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Trit.strongAnd :=
  fun h => absurd (h .«1» 1) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.strongAnd :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.strongAnd a b) = Odbas.Trit.strongAnd (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.and_luk
