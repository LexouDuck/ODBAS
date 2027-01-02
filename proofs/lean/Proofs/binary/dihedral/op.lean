import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Radicable
import Odbas.Towers

/-! (D₂ₙ, ·) -/

namespace binary.dihedral.op
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

-- in a triangle
private theorem rotation : (.r 1 * .r 1 : DihedralGroup 3) ≠ 1 := by decide
private theorem reflection : (.r 1 * .sr 0 : DihedralGroup 3) ≠ .sr 0 * .r 1 := by decide

theorem well_defined :
    Binary.WellDefined ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.wellDefined

theorem closed : Binary.Closed ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.closed

theorem unital : Binary.Unital ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.unital

theorem inversible :
    Binary.Inversible ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.inversible

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.rightCancellative

theorem associative :
    Binary.Associative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.associative

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Commutative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_commutative reflection (h 3)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Anticommutative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_anticommutative rotation (h 3)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAnticommutative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_leftAnticommutative rotation (h 3)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAnticommutative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_rightAnticommutative rotation (h 3)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAbsorbant ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_leftAbsorbant rotation (h 3)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAbsorbant ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_rightAbsorbant rotation (h 3)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Idempotent ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_idempotent rotation (h 3)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_conservative rotation (h 3)

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_unipotent rotation (h 3)

theorem periodic :
    Binary.Periodic ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.periodic

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_leftZeropotent rotation (h 3)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZeropotent ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_rightZeropotent rotation (h 3)

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_leftUnar rotation (h 3)

theorem right_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightUnar ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_rightUnar rotation (h 3)

theorem left_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZero ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_leftZero rotation (h 3)

theorem right_zero :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightZero ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_rightZero rotation (h 3)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_leftAutodistributive rotation (h 3)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightAutodistributive ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_rightAutodistributive rotation (h 3)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_leftSemimedial reflection (h 3)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightSemimedial ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_rightSemimedial reflection (h 3)

theorem medial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Medial ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_medial reflection (h 3)

theorem central :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Central ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h =>
  Groups.not_central rotation (h 3)

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  Groups.rightDivisible

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h => absurd (h 1) (by decide)

theorem solvable :
    ∀ (n : ℕ) [NeZero n], Binary.Solvable ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun n _ => Towers.solvable_twice (P := fun x => ∃ i : ZMod n, x = .r i) ⟨0, rfl⟩
  (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩) (by rintro (a | a) (b | b) <;> exact ⟨_, rfl⟩)
  (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact congrArg DihedralGroup.r (add_comm i j))

theorem simple :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Simple ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h => Towers.not_simple_of (e := (1 : DihedralGroup 3)) (a := .r 1) (b := .sr 0) (N := fun x => x = .r 0 ∨ x = .r 1 ∨ x = .r 2)
  (by decide) ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (h 3)

theorem nilpotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Nilpotent ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun h => Towers.not_nilpotent_of (K := fun x => x = (1 : DihedralGroup 3)) rfl (by decide) (x := .r 1) (by decide) (h 3)

theorem radicable :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.Radicable ((· * ·) : DihedralGroup n → DihedralGroup n → DihedralGroup n) :=
  fun n _ => Radicable.not_square (a := .sr 0) fun x h => by cases x <;> cases h

end binary.dihedral.op
