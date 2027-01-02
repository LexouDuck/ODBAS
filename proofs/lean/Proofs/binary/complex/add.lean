import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℂ, +) -/

namespace binary.complex.add
open Odbas

theorem closed : Binary.Closed ((· + ·) : ℂ → ℂ → ℂ) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : ℂ → ℂ → ℂ) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : ℂ → ℂ → ℂ) := Generic.add_inversible

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : ℂ → ℂ → ℂ) := Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : ℂ → ℂ → ℂ) := Generic.add_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_not_unipotent (x := 1) (by norm_num)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : ℂ → ℂ → ℂ) := Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· + ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· + ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : ℂ → ℂ → ℂ) :=
  Generic.add_not_periodic (x := 1) fun n => by
    rw [nsmul_eq_mul, mul_one]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero

theorem central : ¬ Binary.Central ((· + ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· + ·) : ℂ → ℂ → ℂ) := by (repeat intro); beta_reduce; ring

theorem torsion_free : Binary.TorsionFree ((· + ·) : ℂ → ℂ → ℂ) :=
  Torsion.number (G := ℂ)

theorem radicable : Binary.Radicable ((· + ·) : ℂ → ℂ → ℂ) :=
  Radicable.module

end binary.complex.add
