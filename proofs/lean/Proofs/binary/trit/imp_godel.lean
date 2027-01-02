import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Symmetries

/-! (𝕋, ⇒_G) -/

namespace binary.trit.imp_godel
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.godel := by decide
theorem closed : Closed Odbas.Trit.godel := by decide
theorem unital : ¬ Unital Odbas.Trit.godel := by decide
theorem left_unital : LeftUnital Odbas.Trit.godel := by decide
theorem right_unital : ¬ RightUnital Odbas.Trit.godel := by decide
theorem inversible : ¬ Inversible Odbas.Trit.godel := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.godel := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.godel := by decide
theorem weakly_inversible : WeaklyInversible Odbas.Trit.godel := by decide
theorem regular : Regular Odbas.Trit.godel := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Trit.godel := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.godel := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.godel := by decide
theorem associative : ¬ Associative Odbas.Trit.godel := by decide
theorem flexible : ¬ Flexible Odbas.Trit.godel := by decide
theorem commutative : ¬ Commutative Odbas.Trit.godel := by decide
theorem centerless : ¬ Centerless Odbas.Trit.godel := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.godel := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.godel := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.godel := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.godel := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.godel := by decide
theorem right_absorbant : RightAbsorbant Odbas.Trit.godel := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.godel := by decide
theorem conservative : ¬ Conservative Odbas.Trit.godel := by decide
theorem unipotent : Unipotent Odbas.Trit.godel := by decide
theorem left_zeropotent : LeftZeropotent Odbas.Trit.godel := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.godel := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.godel := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.godel := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.godel := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.godel := by decide
theorem left_autodistributive : LeftAutodistributive Odbas.Trit.godel := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.godel := by decide
theorem moufang : ¬ Moufang Odbas.Trit.godel := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.godel := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.godel := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Trit.godel := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Trit.godel := by decide
theorem medial : ¬ Medial Odbas.Trit.godel := by decide
theorem jordan_identity : JordanIdentity Odbas.Trit.godel := by decide
theorem central : ¬ Central Odbas.Trit.godel := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.godel := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.godel := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Trit.godel := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Trit.godel :=
  fun h => absurd (h .«0» 0 1) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.godel :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.godel a b) = Odbas.Trit.godel (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.imp_godel
