import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℚ, ×) -/

namespace binary.rat.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_leftInversible

theorem left_inversible_except : Binary.Except.LeftInversible ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except : Binary.Except.RightInversible ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except : Binary.Except.LeftCancellative ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except : Binary.Except.RightCancellative ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_rightCancellative ExceptZero.ofField

theorem associative : Binary.Associative ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_absorbant

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_idempotent (x := 2) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_not_rightUnar

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_leftAutodistributive (x := 2) (by norm_num)

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_rightAutodistributive (x := 2) (by norm_num)

theorem left_zero : ¬ Binary.LeftZero ((· * ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· * ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· * ·) : ℚ → ℚ → ℚ) :=
  fun h => absurd (h 2 2) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_uniquelyRegular

theorem central : ¬ Binary.Central ((· * ·) : ℚ → ℚ → ℚ) := fun h => absurd (h 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· * ·) : ℚ → ℚ → ℚ) := by (repeat intro); beta_reduce; ring

theorem left_divisible_except : Binary.Except.LeftDivisible ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem right_divisible_except : Binary.Except.RightDivisible ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except : Binary.Except.Inversible ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem weakly_inversible_except : Binary.Except.WeaklyInversible ((· * ·) : ℚ → ℚ → ℚ) 0 :=
  ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : ℚ → ℚ → ℚ) :=
  Torsion.minus (R := ℚ) (by norm_num)

theorem radicable : ¬ Binary.Radicable ((· * ·) : ℚ → ℚ → ℚ) :=
  Radicable.not_minus

theorem rigid : ¬ Binary.Rigid ((· * ·) : ℚ → ℚ → ℚ) :=
  Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := 2) (by norm_num)

end binary.rat.mul
