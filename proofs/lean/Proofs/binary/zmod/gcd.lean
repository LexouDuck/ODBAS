import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Residues
import Odbas.Symmetries

/-! (ℤ/nℤ, gcd) -/

namespace binary.zmod.gcd
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  Residues.closed

theorem right_unital :
    Binary.RightUnital (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  Residues.rightUnital 0 (NeZero.pos n) (fun a _ => a.gcd_zero_right) fun a _ => a.gcd_zero_left

theorem left_inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftInversible (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftCancellative (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem associative :
    Binary.Associative (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  Residues.associative Nat.gcd_assoc Residues.gcd_lt

theorem commutative :
    Binary.Commutative (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  Residues.commutative Nat.gcd_comm

theorem idempotent : Binary.Idempotent (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  Residues.idempotent Nat.gcd_self

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Unipotent (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftZeropotent (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined :
    Binary.WellDefined (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  Residues.wellDefined

theorem left_unar :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftUnar (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 3) (by decide)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Conservative (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  fun h => absurd (h 5) (by decide)

theorem absorbant : Binary.Absorbant (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  Residues.gcd_absorbant

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid (Odbas.Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) :=
  fun h => Symmetries.not_rigid (fun x => match x with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2) (by decide) (by decide) (a := (2 : ZMod 4)) (by decide) (h 4)

end binary.zmod.gcd
