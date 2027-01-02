import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Radicable
import Odbas.Torsion

/-! (ℚ, +) -/

namespace binary.rat.add
open Odbas

theorem closed : Binary.Closed ((· + ·) : ℚ → ℚ → ℚ) := Generic.add_closed

theorem unital : Binary.Unital ((· + ·) : ℚ → ℚ → ℚ) := Generic.add_unital

theorem inversible : Binary.Inversible ((· + ·) : ℚ → ℚ → ℚ) := Generic.add_inversible

theorem left_cancellative : Binary.LeftCancellative ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_left_cancellative

theorem associative : Binary.Associative ((· + ·) : ℚ → ℚ → ℚ) := Generic.add_associative

theorem commutative : Binary.Commutative ((· + ·) : ℚ → ℚ → ℚ) := Generic.add_commutative

theorem left_absorbant : ¬ Binary.LeftAbsorbant ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_not_leftAbsorbant one_ne_zero

theorem idempotent : ¬ Binary.Idempotent ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_not_idempotent one_ne_zero

theorem unipotent : ¬ Binary.Unipotent ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_not_unipotent (x := 1) (by norm_num)

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_not_leftZeropotent one_ne_zero

theorem well_defined : Binary.WellDefined ((· + ·) : ℚ → ℚ → ℚ) := Generic.add_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_not_leftUnar one_ne_zero

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_not_leftAutodistributive one_ne_zero

theorem left_zero : ¬ Binary.LeftZero ((· + ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· + ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· + ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem periodic : ¬ Binary.Periodic ((· + ·) : ℚ → ℚ → ℚ) :=
  Generic.add_not_periodic (x := 1) fun n => by
    rw [nsmul_eq_mul, mul_one]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero

theorem central : ¬ Binary.Central ((· + ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 0 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· + ·) : ℚ → ℚ → ℚ) := by (repeat intro); beta_reduce; ring

theorem torsion_free : Binary.TorsionFree ((· + ·) : ℚ → ℚ → ℚ) :=
  Torsion.number (G := ℚ)

theorem radicable : Binary.Radicable ((· + ·) : ℚ → ℚ → ℚ) :=
  Radicable.number

end binary.rat.add
