import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries

/-! (𝕋, ×) -/

namespace binary.trit.mul
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.mul := by decide
theorem closed : Closed Odbas.Trit.mul := by decide
theorem unital : Unital Odbas.Trit.mul := by decide
theorem left_unital : LeftUnital Odbas.Trit.mul := by decide
theorem right_unital : RightUnital Odbas.Trit.mul := by decide
theorem inversible : ¬ Inversible Odbas.Trit.mul := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.mul := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.mul := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.mul := by decide
theorem regular : Regular Odbas.Trit.mul := by decide
theorem uniquely_regular : UniquelyRegular Odbas.Trit.mul := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.mul := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.mul := by decide
theorem associative : Associative Odbas.Trit.mul := by decide
theorem flexible : Flexible Odbas.Trit.mul := by decide
theorem commutative : Commutative Odbas.Trit.mul := by decide
theorem centerless : ¬ Centerless Odbas.Trit.mul := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.mul := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.mul := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.mul := by decide
theorem absorbant : Absorbant Odbas.Trit.mul := by decide
theorem left_absorbant : LeftAbsorbant Odbas.Trit.mul := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.mul := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.mul := by decide
theorem conservative : ¬ Conservative Odbas.Trit.mul := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.mul := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.mul := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.mul := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.mul := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.mul := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.mul := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.mul := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.mul := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.mul := by decide
theorem moufang : Moufang Odbas.Trit.mul := by decide
theorem left_alternative : LeftAlternative Odbas.Trit.mul := by decide
theorem right_alternative : RightAlternative Odbas.Trit.mul := by decide
theorem left_semimedial : LeftSemimedial Odbas.Trit.mul := by decide
theorem right_semimedial : RightSemimedial Odbas.Trit.mul := by decide
theorem medial : Medial Odbas.Trit.mul := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.mul := by decide
theorem central : ¬ Central Odbas.Trit.mul := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.mul := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.mul := by decide

theorem torsion_free : ¬ Binary.TorsionFree Odbas.Trit.mul :=
  Repeats.torsion (e := .«1») .«2» 1 (by decide) (by decide) (by decide)

theorem radicable : ¬ Binary.Radicable Odbas.Trit.mul :=
  fun h => absurd (h .«2» 1) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.mul :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.mul a b) = Odbas.Trit.mul (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.mul
