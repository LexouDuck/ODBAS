import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Terms

/-! (𝕋, crz) -/

namespace binary.trit.crz
open Odbas Odbas.Binary

theorem well_defined : WellDefined Odbas.Trit.crz := by decide
theorem closed : Closed Odbas.Trit.crz := by decide
theorem unital : ¬ Unital Odbas.Trit.crz := by decide
theorem left_unital : ¬ LeftUnital Odbas.Trit.crz := by decide
theorem right_unital : ¬ RightUnital Odbas.Trit.crz := by decide
theorem inversible : ¬ Inversible Odbas.Trit.crz := by decide
theorem left_inversible : ¬ LeftInversible Odbas.Trit.crz := by decide
theorem right_inversible : ¬ RightInversible Odbas.Trit.crz := by decide
theorem weakly_inversible : ¬ WeaklyInversible Odbas.Trit.crz := by decide
theorem regular : Regular Odbas.Trit.crz := by decide
theorem uniquely_regular : ¬ UniquelyRegular Odbas.Trit.crz := by decide
theorem left_cancellative : ¬ LeftCancellative Odbas.Trit.crz := by decide
theorem right_cancellative : ¬ RightCancellative Odbas.Trit.crz := by decide
theorem associative : ¬ Associative Odbas.Trit.crz := by decide
theorem flexible : ¬ Flexible Odbas.Trit.crz := by decide
theorem commutative : ¬ Commutative Odbas.Trit.crz := by decide
theorem centerless : ¬ Centerless Odbas.Trit.crz := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.crz := by decide
theorem left_anticommutative : ¬ LeftAnticommutative Odbas.Trit.crz := by decide
theorem right_anticommutative : ¬ RightAnticommutative Odbas.Trit.crz := by decide
theorem absorbant : ¬ Absorbant Odbas.Trit.crz := by decide
theorem left_absorbant : ¬ LeftAbsorbant Odbas.Trit.crz := by decide
theorem right_absorbant : ¬ RightAbsorbant Odbas.Trit.crz := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.crz := by decide
theorem conservative : ¬ Conservative Odbas.Trit.crz := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.crz := by decide
theorem left_zeropotent : ¬ LeftZeropotent Odbas.Trit.crz := by decide
theorem right_zeropotent : ¬ RightZeropotent Odbas.Trit.crz := by decide
theorem left_unar : ¬ LeftUnar Odbas.Trit.crz := by decide
theorem right_unar : ¬ RightUnar Odbas.Trit.crz := by decide
theorem left_zero : ¬ LeftZero Odbas.Trit.crz := by decide
theorem right_zero : ¬ RightZero Odbas.Trit.crz := by decide
theorem left_autodistributive : ¬ LeftAutodistributive Odbas.Trit.crz := by decide
theorem right_autodistributive : ¬ RightAutodistributive Odbas.Trit.crz := by decide
theorem moufang : ¬ Moufang Odbas.Trit.crz := by decide
theorem left_alternative : ¬ LeftAlternative Odbas.Trit.crz := by decide
theorem right_alternative : ¬ RightAlternative Odbas.Trit.crz := by decide
theorem left_semimedial : ¬ LeftSemimedial Odbas.Trit.crz := by decide
theorem right_semimedial : ¬ RightSemimedial Odbas.Trit.crz := by decide
theorem medial : ¬ Medial Odbas.Trit.crz := by decide
theorem jordan_identity : ¬ JordanIdentity Odbas.Trit.crz := by decide
theorem central : ¬ Central Odbas.Trit.crz := by decide
theorem left_divisible : ¬ LeftDivisible Odbas.Trit.crz := by decide
theorem right_divisible : ¬ RightDivisible Odbas.Trit.crz := by decide

theorem uniquely_regular_not_unique : Binary.NotUnique.UniquelyRegular Odbas.Trit.crz := by decide

theorem power_associative : ¬ Binary.PowerAssociative Odbas.Trit.crz :=
  fun h => absurd (h .«0» 0 1) (by decide)

-- Not proved here, though the rules may settle it: periodic, power-associative

/-- All the functions of one variable that it can make, as their three values: six out of 27, and none of them
always has the same value. -/
private abbrev made : List (Trit × Trit × Trit) := [(.«0», .«1», .«0»), (.«0», .«1», .«1»), (.«0», .«1», .«2»), (.«1», .«0», .«0»), (.«1», .«0», .«1»), (.«1», .«0», .«2»)]

theorem functionally_complete : ¬ Binary.FunctionallyComplete Odbas.Trit.crz :=
  Terms.not_complete_unary (fun f => (f .«0», f .«1», f .«2») ∈ made) (by decide)
    (fun f g hf hg => by
      show (Trit.crz _ _, Trit.crz _ _, Trit.crz _ _) ∈ made
      generalize f .«0» = a at *; generalize f .«1» = b at *; generalize f .«2» = c at *
      generalize g .«0» = a' at *; generalize g .«1» = b' at *; generalize g .«2» = c' at *
      have all : ∀ p ∈ made, ∀ q ∈ made, (Trit.crz p.1 q.1, Trit.crz p.2.1 q.2.1, Trit.crz p.2.2 q.2.2) ∈ made := by decide
      exact all _ hf _ hg) (f := fun _ => .«0») (by decide)

theorem left_regular : ¬ Binary.LeftRegular Odbas.Trit.crz :=
  by decide

theorem radicable : ¬ Binary.Radicable Odbas.Trit.crz :=
  fun h => absurd (h .«2» 1) (by decide)

/-- What the three elements become. -/
private def moved (x y z : Trit) : Trit → Trit
  | .«0» => x
  | .«1» => y
  | .«2» => z

theorem rigid : Binary.Rigid Odbas.Trit.crz :=
  fun f _ b _ h => by
  have key : ∀ x y z : Trit, (∀ a b, moved x y z a = moved x y z b → a = b) →
      (∀ a b, moved x y z (Odbas.Trit.crz a b) = Odbas.Trit.crz (moved x y z a) (moved x y z b)) → ∀ a, moved x y z a = a := by decide
  have e : f = moved (f .«0») (f .«1») (f .«2») := funext fun a => by cases a <;> rfl
  have k := key (f .«0») (f .«1») (f .«2»)
  rw [← e] at k
  exact k (fun x y l => by rw [← b x, l, b]) h

end binary.trit.crz
