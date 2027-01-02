import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Residues

/-! (ℤ/nℤ, lcm) -/

namespace binary.zmod.lcm
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  Residues.closed

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem associative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Associative (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5) (by decide)

theorem commutative :
    Binary.Commutative (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  Residues.commutative Nat.lcm_comm

theorem right_absorbant :
    Binary.RightAbsorbant (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  Residues.rightAbsorbant 0 (NeZero.pos n) fun a _ => a.lcm_zero_right

theorem idempotent : Binary.Idempotent (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  Residues.idempotent Nat.lcm_self

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined :
    Binary.WellDefined (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  Residues.wellDefined

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_autodistributive :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAutodistributive (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5) (by decide)

theorem left_alternative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftAlternative (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5) (by decide)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5) (by decide)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5) (by decide)

theorem unital : Binary.Unital (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  Residues.lcm_unital

theorem periodic :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Periodic (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => by
  obtain ⟨e, n, g⟩ := h 3
  have only : ∀ e : ZMod 3, Odbas.Residues.lift Nat.lcm 1 e = 1 → e = 1 := by decide
  obtain rfl := only e (n 1).1
  -- every power of 0 is 0
  have zero : ∀ k, Binary.power (Odbas.Residues.lift Nat.lcm : ZMod 3 → ZMod 3 → ZMod 3) 0 k = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (Odbas.Residues.lift Nat.lcm · 0) ih).trans (by decide)
  obtain ⟨k, hk⟩ := g 0
  exact absurd ((zero k).symm.trans hk) (by decide)

theorem uniquely_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.UniquelyRegular (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5 2) (by decide)

theorem uniquely_regular_not_unique :
    ∀ (n : ℕ) [NeZero n], Binary.NotUnique.UniquelyRegular (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun _ _ a =>
  have h := Residues.idempotent Nat.lcm_self a
  ⟨a, (congrArg (Residues.lift Nat.lcm · a) h).trans h, (congrArg (Residues.lift Nat.lcm · a) h).trans h⟩

theorem moufang :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Moufang (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5 2 1 3) (by decide)

theorem left_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftRegular (Odbas.Residues.lift Nat.lcm : ZMod n → ZMod n → ZMod n) :=
  fun h => by
  exact absurd (h 5 2 3) (by decide)

end binary.zmod.lcm
