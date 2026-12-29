import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic

/-! (ℚ, ×) -/

namespace binary.rat.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : ℚ → ℚ → ℚ) := Generic.mul_unital

theorem left_inversible : ¬ Binary.LeftInversible ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_leftInversible

theorem right_inversible : ¬ Binary.RightInversible ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_rightInversible

theorem left_cancellative : ¬ Binary.LeftCancellative ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative : ¬ Binary.RightCancellative ((· * ·) : ℚ → ℚ → ℚ) :=
  Generic.mul_not_rightCancellative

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

end binary.rat.mul
