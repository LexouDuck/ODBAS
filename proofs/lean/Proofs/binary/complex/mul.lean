import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℂ, ×) -/

namespace binary.complex.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_rightInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_rightCancellative

theorem associative : Binary.Associative ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_associative

theorem commutative : Binary.Commutative ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_commutative

theorem absorbant : Binary.Absorbant ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_absorbant

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_idempotent (x := 2) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_not_unipotent

theorem left_zeropotent : ¬ Binary.LeftZeropotent ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent : ¬ Binary.RightZeropotent ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_rightZeropotent

theorem well_defined : Binary.WellDefined ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : ℂ → ℂ → ℂ) := Generic.mul_not_rightUnar

theorem left_autodistributive : ¬ Binary.LeftAutodistributive ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_leftAutodistributive (x := 2) (by norm_num)

theorem right_autodistributive : ¬ Binary.RightAutodistributive ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_not_rightAutodistributive (x := 2) (by norm_num)

theorem left_zero : ¬ Binary.LeftZero ((· * ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· * ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem conservative : ¬ Binary.Conservative ((· * ·) : ℂ → ℂ → ℂ) :=
  fun h => absurd (h 2 2) (by norm_num)

theorem uniquely_regular : Binary.UniquelyRegular ((· * ·) : ℂ → ℂ → ℂ) :=
  Generic.mul_uniquelyRegular

theorem central : ¬ Binary.Central ((· * ·) : ℂ → ℂ → ℂ) := fun h => absurd (h 0 1) (by norm_num)

theorem moufang : Binary.Moufang ((· * ·) : ℂ → ℂ → ℂ) := by (repeat intro); beta_reduce; ring

end binary.complex.mul
