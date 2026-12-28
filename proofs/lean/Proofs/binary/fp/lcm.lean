import Mathlib.Algebra.Field.ZMod
import Odbas.Residues
import Odbas.Generic

/-! (𝔽ₚ, lcm) -/

namespace binary.fp.lcm
open Odbas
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

end binary.fp.lcm
