import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Generic

/-! (ℍ, ×) -/

namespace binary.quaternion.mul
open Odbas

theorem closed : Binary.Closed ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_closed

theorem unital : Binary.Unital ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_unital

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_rightInversible

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_rightCancellative

theorem associative : Binary.Associative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_associative

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) := fun h => by
  have := congrArg QuaternionAlgebra.imK (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  norm_num at this

theorem absorbant : Binary.Absorbant ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_absorbant

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_idempotent (x := 2) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_rightZeropotent

theorem well_defined :
    Binary.WellDefined ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_wellDefined

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_leftUnar

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_leftAutodistributive (x := 2) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_rightAutodistributive (x := 2) fun h => absurd (congrArg QuaternionAlgebra.re h) (by norm_num)

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) := fun h => by
  have := congrArg QuaternionAlgebra.imJ (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ 1)
  norm_num at this

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => by
  have := congrArg QuaternionAlgebra.imJ (h ⟨0, 1, 0, 0⟩ 1 ⟨0, 0, 1, 0⟩)
  norm_num at this

theorem left_zero : ¬ Binary.LeftZero ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 1 0) (by norm_num)

theorem right_zero : ¬ Binary.RightZero ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem uniquely_regular :
    Binary.UniquelyRegular ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_uniquelyRegular

theorem central : ¬ Binary.Central ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  fun h => absurd (h 0 1) (by norm_num)

theorem centerless : ¬ Binary.Centerless ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_centerless

end binary.quaternion.mul
