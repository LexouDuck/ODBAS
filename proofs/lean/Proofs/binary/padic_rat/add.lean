import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℚₚ, +), partly from the first drafts of these proofs -/

namespace binary.padic_rat.add
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· + ·) : Padic p → Padic p → Padic p) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : Padic p → Padic p → Padic p) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : Padic p → Padic p → Padic p) := by
  refine ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun a => ?_⟩
  use -a
  constructor
  · simp
  · simp

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_not_unipotent (x := 1) (by norm_num)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem periodic : ¬ Binary.Periodic ((· + ·) : Padic p → Padic p → Padic p) :=
  Generic.add_not_periodic (x := 1) fun n => by
    rw [nsmul_eq_mul, mul_one]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero

theorem torsion_free :
    ∀ (p : ℕ) [Fact p.Prime], Binary.TorsionFree ((· + ·) : Padic p → Padic p → Padic p) :=
  fun p _ => Torsion.number (G := Padic p)

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], Binary.Radicable ((· + ·) : Padic p → Padic p → Padic p) :=
  fun p _ => Radicable.number

end binary.padic_rat.add
