import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Residues
import Odbas.Symmetries

/-! (ℤ/nℤ, min) -/

namespace binary.zmod.min
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.closed

theorem right_unital :
    Binary.RightUnital (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.rightUnital (n - 1) (Nat.sub_one_lt (NeZero.ne n))
    (fun _ h => Nat.min_eq_left (Nat.le_pred_of_lt h)) fun _ h => Nat.min_eq_right (Nat.le_pred_of_lt h)

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem associative :
    Binary.Associative (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.associative Nat.min_assoc Residues.min_lt

theorem commutative :
    Binary.Commutative (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.commutative Nat.min_comm

theorem right_absorbant :
    Binary.RightAbsorbant (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.rightAbsorbant 0 (NeZero.pos n) fun a _ => a.min_zero

theorem idempotent : Binary.Idempotent (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.idempotent Nat.min_self

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined :
    Binary.WellDefined (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.wellDefined

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem conservative :
    Binary.Conservative (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  Residues.conservative fun a b => by change min a b = a ∨ min a b = b; omega

theorem rigid :
    ∀ (n : ℕ) [NeZero n], Binary.Rigid (Odbas.Residues.lift Nat.min : ZMod n → ZMod n → ZMod n) :=
  fun _ _ => Symmetries.residues_min

end binary.zmod.min
