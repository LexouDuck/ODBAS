import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum
import Odbas.Groups
import Odbas.Radicable
import Odbas.Towers

/-! (Sₙ, ·) -/

namespace binary.symmetric.op
open Odbas
variable (n : ℕ)
set_option linter.unusedSectionVars false

-- the rotation of 3 objects, and two of their swaps
private theorem rotation : finRotate 3 * finRotate 3 ≠ 1 := by decide
private theorem swaps : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠
    Equiv.swap 1 2 * Equiv.swap 0 1 := by decide

theorem well_defined :
    Binary.WellDefined ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.wellDefined

theorem closed :
    Binary.Closed ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.closed

theorem unital :
    Binary.Unital ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.unital

theorem inversible :
    Binary.Inversible ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.inversible

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.uniquelyRegular

theorem left_cancellative :
    Binary.LeftCancellative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.leftCancellative

theorem right_cancellative :
    Binary.RightCancellative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.rightCancellative

theorem associative :
    Binary.Associative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.associative

theorem commutative :
    ¬ ∀ (n : ℕ), Binary.Commutative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_commutative swaps (h 3)

theorem anticommutative :
    ¬ ∀ (n : ℕ), Binary.Anticommutative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_anticommutative rotation (h 3)

theorem left_anticommutative :
    ¬ ∀ (n : ℕ), Binary.LeftAnticommutative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_leftAnticommutative rotation (h 3)

theorem right_anticommutative :
    ¬ ∀ (n : ℕ), Binary.RightAnticommutative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_rightAnticommutative rotation (h 3)

theorem left_absorbant :
    ¬ ∀ (n : ℕ), Binary.LeftAbsorbant ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_leftAbsorbant rotation (h 3)

theorem right_absorbant :
    ¬ ∀ (n : ℕ), Binary.RightAbsorbant ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_rightAbsorbant rotation (h 3)

theorem idempotent :
    ¬ ∀ (n : ℕ), Binary.Idempotent ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_idempotent rotation (h 3)

theorem conservative :
    ¬ ∀ (n : ℕ), Binary.Conservative ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_conservative rotation (h 3)

theorem unipotent :
    ¬ ∀ (n : ℕ), Binary.Unipotent ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_unipotent rotation (h 3)

theorem periodic :
    Binary.Periodic ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.periodic

theorem left_zeropotent :
    ¬ ∀ (n : ℕ), Binary.LeftZeropotent ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_leftZeropotent rotation (h 3)

theorem right_zeropotent :
    ¬ ∀ (n : ℕ), Binary.RightZeropotent ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_rightZeropotent rotation (h 3)

theorem left_unar :
    ¬ ∀ (n : ℕ), Binary.LeftUnar ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_leftUnar rotation (h 3)

theorem right_unar :
    ¬ ∀ (n : ℕ), Binary.RightUnar ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_rightUnar rotation (h 3)

theorem left_zero :
    ¬ ∀ (n : ℕ), Binary.LeftZero ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_leftZero rotation (h 3)

theorem right_zero :
    ¬ ∀ (n : ℕ), Binary.RightZero ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_rightZero rotation (h 3)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ), Binary.LeftAutodistributive ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_leftAutodistributive rotation (h 3)

theorem right_autodistributive :
    ¬ ∀ (n : ℕ), Binary.RightAutodistributive ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_rightAutodistributive rotation (h 3)

theorem left_semimedial :
    ¬ ∀ (n : ℕ), Binary.LeftSemimedial ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_leftSemimedial swaps (h 3)

theorem right_semimedial :
    ¬ ∀ (n : ℕ), Binary.RightSemimedial ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_rightSemimedial swaps (h 3)

theorem medial :
    ¬ ∀ (n : ℕ), Binary.Medial ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_medial swaps (h 3)

theorem central :
    ¬ ∀ (n : ℕ), Binary.Central ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h =>
  Groups.not_central rotation (h 3)

theorem left_divisible :
    Binary.LeftDivisible ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.leftDivisible

theorem right_divisible :
    Binary.RightDivisible ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.rightDivisible

theorem centerless :
    ¬ ∀ (n : ℕ), Binary.Centerless ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h => absurd (h 2) (by decide)

theorem centerless_except :
    ∀ (n : ℕ), n ≠ 2 → Binary.Centerless ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  Groups.symmetric_centerless

theorem solvable :
    ¬ ∀ (n : ℕ), Binary.Solvable ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h => Towers.not_solvable Towers.not_solvable_symmetric (h 5)

theorem simple :
    ¬ ∀ (n : ℕ), Binary.Simple ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h => Towers.not_simple_hom Equiv.Perm.sign (a := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) (b := Equiv.swap 0 1)
  (by decide) (by decide) (by decide) (h 3)

theorem radicable :
    ¬ ∀ (n : ℕ), Binary.Radicable ((· * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
  fun h => Radicable.not_square (a := Equiv.swap (0 : Fin 2) 1) (by decide) (h 2)

end binary.symmetric.op
