import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Residues

/-! (𝔽ₚ, lcm) -/

namespace binary.fp.lcm
open Odbas

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  Residues.closed

theorem left_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftInversible (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftCancellative (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Associative (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (@h 5 ⟨by decide⟩) (by decide)

theorem commutative :
    Binary.Commutative (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  Residues.commutative Nat.lcm_comm

theorem right_absorbant :
    Binary.RightAbsorbant (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  Residues.rightAbsorbant 0 (NeZero.pos p) fun a _ => a.lcm_zero_right

theorem idempotent : Binary.Idempotent (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  Residues.idempotent Nat.lcm_self

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Unipotent (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftZeropotent (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined :
    Binary.WellDefined (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  Residues.wellDefined

theorem left_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftUnar (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_autodistributive :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAutodistributive (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (@h 5 ⟨by decide⟩) (by decide)

theorem left_alternative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftAlternative (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (@h 5 ⟨by decide⟩) (by decide)

theorem left_semimedial :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftSemimedial (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (@h 5 ⟨by decide⟩) (by decide)

theorem conservative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Conservative (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (@h 5 ⟨by decide⟩) (by decide)

theorem unital : Binary.Unital (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  Residues.lcm_unital

theorem periodic :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Periodic (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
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
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.UniquelyRegular (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 5 2) (by decide)

theorem uniquely_regular_not_unique :
    ∀ (p : ℕ) [Fact p.Prime], Binary.NotUnique.UniquelyRegular (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun _ _ a =>
  have h := Residues.idempotent Nat.lcm_self a
  ⟨a, (congrArg (Residues.lift Nat.lcm · a) h).trans h, (congrArg (Residues.lift Nat.lcm · a) h).trans h⟩

theorem moufang :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Moufang (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 5 2 1 3) (by decide)

theorem left_regular :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftRegular (Odbas.Residues.lift Nat.lcm : ZMod p → ZMod p → ZMod p) :=
  fun h => by
  exact absurd (h 5 2 3) (by decide)

end binary.fp.lcm
