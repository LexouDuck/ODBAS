import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum
import Odbas.Finite
import Odbas.Generic
import Odbas.Radicable
import Odbas.Towers

/-! (𝔽ₚ, +) -/

namespace binary.fp.add
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· + ·) : ZMod p → ZMod p → ZMod p) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : ZMod p → ZMod p → ZMod p) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_inversible

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Binary.Unipotent ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  fun h => absurd (h 3) (by decide)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem periodic : Binary.Periodic ((· + ·) : ZMod p → ZMod p → ZMod p) := Finite.add_periodic

theorem simple : ∀ (p : ℕ) [Fact p.Prime], Binary.Simple ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  fun p _ =>
  have : IsSimpleGroup (Multiplicative (ZMod p)) := isSimpleGroup_of_prime_card (p := p) (by simp)
  Towers.simple (G := Multiplicative (ZMod p))

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Radicable ((· + ·) : ZMod p → ZMod p → ZMod p) :=
  fun p _ => Radicable.not_add (p - 1) (a := 1) fun x h => by
    rw [Nat.sub_add_cancel (Fact.out (p := p.Prime)).one_le, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul] at h; exact zero_ne_one h

end binary.fp.add
