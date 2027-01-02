import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℝ, ×) -/

namespace binary.real.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_leftInversible

theorem left_inversible_except : Binary.Except.LeftInversible ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except : Binary.Except.RightInversible ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except : Binary.Except.LeftCancellative ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except : Binary.Except.RightCancellative ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_rightCancellative ExceptZero.ofField

theorem associative : Binary.Associative ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_absorbant

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_idempotent (x := 2) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_not_rightUnar

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_leftAutodistributive (x := 2) (by norm_num)

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_rightAutodistributive (x := 2) (by norm_num)

theorem left_zero : ¬ Binary.LeftZero ((· * ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· * ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· * ·) : ℝ → ℝ → ℝ) :=
  fun h => absurd (h 2 2) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_uniquelyRegular

theorem central : ¬ Binary.Central ((· * ·) : ℝ → ℝ → ℝ) := fun h => absurd (h 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· * ·) : ℝ → ℝ → ℝ) := by (repeat intro); beta_reduce; ring

theorem left_divisible_except : Binary.Except.LeftDivisible ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem right_divisible_except : Binary.Except.RightDivisible ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except : Binary.Except.Inversible ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem weakly_inversible_except : Binary.Except.WeaklyInversible ((· * ·) : ℝ → ℝ → ℝ) 0 :=
  ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : ℝ → ℝ → ℝ) :=
  Torsion.minus (R := ℝ) (by norm_num)

theorem radicable : ¬ Binary.Radicable ((· * ·) : ℝ → ℝ → ℝ) :=
  Radicable.not_minus

theorem rigid : ¬ Binary.Rigid ((· * ·) : ℝ → ℝ → ℝ) :=
  Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := 2) (by norm_num)

end binary.real.mul
