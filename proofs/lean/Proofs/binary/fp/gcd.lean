import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Residues
import Odbas.Symmetries

/-! (𝔽ₚ, gcd) -/

namespace binary.fp.gcd
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  Residues.closed

theorem right_unital :
    Binary.RightUnital (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  Residues.rightUnital 0 (NeZero.pos p) (fun a _ => a.gcd_zero_right) fun a _ => a.gcd_zero_left

theorem left_inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftInversible (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftCancellative (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem associative :
    Binary.Associative (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  Residues.associative Nat.gcd_assoc Residues.gcd_lt

theorem commutative :
    Binary.Commutative (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  Residues.commutative Nat.gcd_comm

theorem idempotent : Binary.Idempotent (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  Residues.idempotent Nat.gcd_self

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Unipotent (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftZeropotent (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem well_defined :
    Binary.WellDefined (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  Residues.wellDefined

theorem left_unar :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.LeftUnar (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem conservative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Conservative (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (@h 5 ⟨by decide⟩) (by decide)

theorem absorbant : Binary.Absorbant (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  Residues.gcd_absorbant

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem rigid :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Rigid (Odbas.Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) :=
  fun h => Symmetries.not_rigid (fun x => if x = 7 then 11 else if x = 11 then 7 else x) (by decide) (by decide) (a := (7 : ZMod 13)) (by decide) (h 13)

end binary.fp.gcd
