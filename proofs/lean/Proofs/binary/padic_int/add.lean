import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℤₚ, +) -/

namespace binary.padic_int.add
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_inversible

theorem left_cancellative :
    Binary.LeftCancellative ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_commutative

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_not_unipotent (x := 1) (by norm_num)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem periodic : ¬ Binary.Periodic ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  Generic.add_not_periodic (x := 1) fun n => by
    rw [nsmul_eq_mul, mul_one]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero

theorem torsion_free :
    ∀ (p : ℕ) [Fact p.Prime], Binary.TorsionFree ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun p _ => Torsion.number (G := PadicInt p)

theorem radicable :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Binary.Radicable ((· + ·) : PadicInt p → PadicInt p → PadicInt p) :=
  fun p _ => Radicable.not_add (p - 1) (a := 1) fun x h => by
    rw [Nat.sub_add_cancel (Fact.out (p := p.Prime)).one_le, nsmul_eq_mul] at h
    exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one x h)

end binary.padic_int.add
