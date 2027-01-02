import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Radicable
import Odbas.Towers

/-! (Aₙ, ·) -/

namespace binary.alternating.op
open Odbas
variable (n : ℕ) [Fact (2 ≤ n)]
set_option linter.unusedSectionVars false

private instance : Fact (2 ≤ 4) := ⟨by decide⟩
-- two rotations of three objects among four
private def u : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def v : alternatingGroup (Fin 4) := ⟨Equiv.swap 1 2 * Equiv.swap 2 3,
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private theorem one_cycle : u * u ≠ 1 := by decide
private theorem two_cycles : u * v ≠ v * u := by decide

theorem well_defined :
    Binary.WellDefined ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.wellDefined

theorem closed :
    Binary.Closed ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.closed

theorem unital :
    Binary.Unital ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.unital

theorem inversible :
    Binary.Inversible ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.inversible

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.rightCancellative

theorem associative :
    Binary.Associative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.associative

theorem commutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Commutative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_commutative two_cycles (h 4)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Anticommutative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_anticommutative one_cycle (h 4)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftAnticommutative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_leftAnticommutative one_cycle (h 4)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightAnticommutative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_rightAnticommutative one_cycle (h 4)

theorem left_absorbant :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftAbsorbant ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_leftAbsorbant one_cycle (h 4)

theorem right_absorbant :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightAbsorbant ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_rightAbsorbant one_cycle (h 4)

theorem idempotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Idempotent ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_idempotent one_cycle (h 4)

theorem conservative :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Conservative ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_conservative one_cycle (h 4)

theorem unipotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Unipotent ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_unipotent one_cycle (h 4)

theorem periodic :
    Binary.Periodic ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.periodic

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftZeropotent ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_leftZeropotent one_cycle (h 4)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightZeropotent ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_rightZeropotent one_cycle (h 4)

theorem left_unar :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftUnar ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_leftUnar one_cycle (h 4)

theorem right_unar :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightUnar ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_rightUnar one_cycle (h 4)

theorem left_zero :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftZero ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_leftZero one_cycle (h 4)

theorem right_zero :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightZero ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_rightZero one_cycle (h 4)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftAutodistributive ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_leftAutodistributive one_cycle (h 4)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightAutodistributive ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_rightAutodistributive one_cycle (h 4)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.LeftSemimedial ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_leftSemimedial two_cycles (h 4)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.RightSemimedial ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_rightSemimedial two_cycles (h 4)

theorem medial :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Medial ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_medial two_cycles (h 4)

theorem central :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Central ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h =>
  Groups.not_central one_cycle (h 4)

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.rightDivisible

theorem centerless :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Centerless ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h => by
  have : Fact (2 ≤ 3) := ⟨by decide⟩
  exact absurd (h 3) (by decide)

theorem centerless_except :
    ∀ (n : ℕ) [Fact (2 ≤ n)], n ≠ 3 → Binary.Centerless ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  Groups.alternating_centerless

private instance : Fact (2 ≤ 2) := ⟨le_refl 2⟩

theorem simple :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Simple ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h => by
  have all : ∀ x : Equiv.Perm (Fin 2), Equiv.Perm.sign x = 1 → x = 1 := by decide
  have : Subsingleton (alternatingGroup (Fin 2)) := ⟨fun a b => Subtype.ext ((all _ (Equiv.Perm.mem_alternatingGroup.mp a.2)).trans (all _ (Equiv.Perm.mem_alternatingGroup.mp b.2)).symm)⟩
  exact Towers.not_simple_one (h 2)

private instance : Fact (2 ≤ 5) := ⟨by decide⟩

theorem solvable :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Solvable ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h => Towers.not_solvable Towers.not_solvable_alternating (h 5)

private instance : Fact (2 ≤ 3) := ⟨by decide⟩

theorem radicable :
    ¬ ∀ (n : ℕ) [Fact (2 ≤ n)], Binary.Radicable ((· * ·) : alternatingGroup (Fin n) → alternatingGroup (Fin n) → alternatingGroup (Fin n)) :=
  fun h => Radicable.not_mul 2 (G := alternatingGroup (Fin 3)) (a := ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap]⟩) (fun x e => by
    have all : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 → x ^ 3 ≠ Equiv.swap 0 1 * Equiv.swap 0 2 := by decide
    exact all x.1 (Equiv.Perm.mem_alternatingGroup.mp x.2) (congrArg Subtype.val e)) (h 3)

end binary.alternating.op
