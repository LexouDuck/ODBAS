import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Radicable
import Odbas.Towers

/-! (Q₄ₙ, ·) -/

namespace binary.dicyclic.op
open Odbas
variable (n : ℕ) [Fact (2 ≤ n)]
set_option linter.unusedSectionVars false

private instance : NeZero n := ⟨by have := Fact.out (p := 2 ≤ n); omega⟩
private instance : Fact (2 ≤ 2) := ⟨le_refl 2⟩
-- in the quaternion group, where a is i, and x is j
private theorem i_i : (.a 1 * .a 1 : QuaternionGroup 2) ≠ 1 := by decide
private theorem i_j : (.a 1 * .xa 0 : QuaternionGroup 2) ≠ .xa 0 * .a 1 := by decide

theorem well_defined :
    Binary.WellDefined ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.wellDefined

theorem closed :
    Binary.Closed ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.closed

theorem unital :
    Binary.Unital ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.unital

theorem inversible :
    Binary.Inversible ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.inversible

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.rightCancellative

theorem associative :
    Binary.Associative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.associative

theorem commutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Commutative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_commutative i_j (h 2)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Anticommutative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_anticommutative i_i (h 2)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftAnticommutative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_leftAnticommutative i_i (h 2)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightAnticommutative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_rightAnticommutative i_i (h 2)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftAbsorbant ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_leftAbsorbant i_i (h 2)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightAbsorbant ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_rightAbsorbant i_i (h 2)

theorem idempotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Idempotent ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_idempotent i_i (h 2)

theorem conservative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Conservative ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_conservative i_i (h 2)

theorem unipotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Unipotent ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_unipotent i_i (h 2)

theorem periodic :
    Binary.Periodic ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.periodic

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftZeropotent ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_leftZeropotent i_i (h 2)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightZeropotent ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_rightZeropotent i_i (h 2)

theorem left_unar :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftUnar ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_leftUnar i_i (h 2)

theorem right_unar :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightUnar ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_rightUnar i_i (h 2)

theorem left_zero :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftZero ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_leftZero i_i (h 2)

theorem right_zero :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightZero ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_rightZero i_i (h 2)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftAutodistributive ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_leftAutodistributive i_i (h 2)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightAutodistributive ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_rightAutodistributive i_i (h 2)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftSemimedial ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_leftSemimedial i_j (h 2)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightSemimedial ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_rightSemimedial i_j (h 2)

theorem medial :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Medial ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_medial i_j (h 2)

theorem central :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Central ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h =>
  Groups.not_central i_i (h 2)

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  Groups.rightDivisible

theorem centerless :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Centerless ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h => absurd (h 2) (by decide)

theorem simple :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Simple ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h => Towers.not_simple_center (z := (.a 2 : QuaternionGroup 2)) (by decide) (by decide)
  (fun c => absurd (c (.a 1) (.xa 0)) (by decide)) (h 2)

theorem solvable :
    ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Solvable ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun n _ => Towers.solvable_twice (P := fun x => ∃ i : ZMod (2 * n), x = .a i) ⟨0, rfl⟩
  (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩) (by rintro (a | a) (b | b) <;> exact ⟨_, rfl⟩)
  (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact congrArg QuaternionGroup.a (add_comm i j))

private instance : Fact (2 ≤ 3) := ⟨by decide⟩

theorem nilpotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Nilpotent ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun h => Towers.not_nilpotent_of (K := fun x => x = (1 : QuaternionGroup 3) ∨ x = .a 3) (.inl rfl) (by decide) (x := .a 1) (by decide) (h 3)

theorem radicable :
    ∀ (n : ℕ) [Fact (2 ≤ n)], ¬ Binary.Radicable ((· * ·) : QuaternionGroup n → QuaternionGroup n → QuaternionGroup n) :=
  fun n _ => Radicable.not_square (a := .xa 0) fun x h => by cases x <;> cases h

end binary.dicyclic.op
