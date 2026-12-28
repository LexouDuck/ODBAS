import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℝ, ×) -/

namespace binary.real.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ℝ → ℝ → ℝ) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_rightInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : ℝ → ℝ → ℝ) :=
  Generic.mul_not_rightCancellative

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

end binary.real.mul
