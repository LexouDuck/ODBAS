import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Residues
import Odbas.Symmetries

/-! (𝔽ₚ, min) -/

namespace binary.fp.min
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.closed

theorem right_unital :
    Binary.RightUnital (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.rightUnital (p - 1) (Nat.sub_one_lt (NeZero.ne p))
    (fun _ h => Nat.min_eq_left (Nat.le_pred_of_lt h)) fun _ h => Nat.min_eq_right (Nat.le_pred_of_lt h)

theorem left_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftInversible (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftCancellative (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem associative :
    Binary.Associative (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.associative Nat.min_assoc Residues.min_lt

theorem commutative :
    Binary.Commutative (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.commutative Nat.min_comm

theorem right_absorbant :
    Binary.RightAbsorbant (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.rightAbsorbant 0 (NeZero.pos p) fun a _ => a.min_zero

theorem idempotent : Binary.Idempotent (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.idempotent Nat.min_self

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Unipotent (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftZeropotent (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined :
    Binary.WellDefined (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.wellDefined

theorem left_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftUnar (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem conservative :
    Binary.Conservative (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  Residues.conservative fun a b => by change min a b = a ∨ min a b = b; omega

theorem rigid :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Rigid (Odbas.Residues.lift Nat.min : ZMod p → ZMod p → ZMod p) :=
  fun _ _ => Symmetries.residues_min

end binary.fp.min
