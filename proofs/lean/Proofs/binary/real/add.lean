import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝ, +) -/

namespace binary.real.add
open Odbas

theorem closed : Binary.Closed ((· + ·) : ℝ → ℝ → ℝ) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : ℝ → ℝ → ℝ) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : ℝ → ℝ → ℝ) := Generic.add_inversible

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : ℝ → ℝ → ℝ) := Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : ℝ → ℝ → ℝ) := Generic.add_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_not_unipotent (x := 1) (by norm_num)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : ℝ → ℝ → ℝ) := Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· + ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· + ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : ℝ → ℝ → ℝ) :=
  Generic.add_not_periodic (x := 1) fun n => by
    rw [nsmul_eq_mul, mul_one]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero

theorem central : ¬ Binary.Central ((· + ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· + ·) : ℝ → ℝ → ℝ) := by (repeat intro); beta_reduce; ring

theorem torsion_free : Binary.TorsionFree ((· + ·) : ℝ → ℝ → ℝ) :=
  Torsion.number (G := ℝ)

theorem radicable : Binary.Radicable ((· + ·) : ℝ → ℝ → ℝ) :=
  Radicable.module

end binary.real.add
