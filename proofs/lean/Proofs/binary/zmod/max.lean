import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Residues
import Odbas.Symmetries

/-! (ℤ/nℤ, max) -/

namespace binary.zmod.max
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.closed

theorem right_unital :
    Binary.RightUnital (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.rightUnital 0 (NeZero.pos n) (fun a _ => a.max_zero) fun a _ => a.zero_max

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem associative :
    Binary.Associative (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.associative Nat.max_assoc Residues.max_lt

theorem commutative :
    Binary.Commutative (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.commutative Nat.max_comm

theorem right_absorbant :
    Binary.RightAbsorbant (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.rightAbsorbant (n - 1) (Nat.sub_one_lt (NeZero.ne n)) fun _ h =>
    Nat.max_eq_right (Nat.le_pred_of_lt h)

theorem idempotent : Binary.Idempotent (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.idempotent Nat.max_self

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined :
    Binary.WellDefined (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.wellDefined

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem conservative :
    Binary.Conservative (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  Residues.conservative fun a b => by change max a b = a ∨ max a b = b; omega

theorem rigid :
    ∀ (n : ℕ) [NeZero n], Binary.Rigid (Odbas.Residues.lift Nat.max : ZMod n → ZMod n → ZMod n) :=
  fun _ _ => Symmetries.residues_max

end binary.zmod.max
