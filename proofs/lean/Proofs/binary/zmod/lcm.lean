import Mathlib.Data.ZMod.Basic
import Odbas.Residues
import Odbas.Generic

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

end binary.zmod.lcm
