import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ExceptZero
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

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

theorem left_inversible_except :
    Binary.Except.LeftInversible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_leftInversible (fun _ => inv_mul_cancel₀)

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_rightInversible

theorem right_inversible_except :
    Binary.Except.RightInversible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_rightInversible (fun _ => mul_inv_cancel₀)

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_leftCancellative

theorem left_cancellative_except :
    Binary.Except.LeftCancellative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_leftCancellative ExceptZero.ofField

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Generic.mul_not_rightCancellative

theorem right_cancellative_except :
    Binary.Except.RightCancellative ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_rightCancellative ExceptZero.ofField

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

theorem left_divisible_except :
    Binary.Except.LeftDivisible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_leftDivisible ExceptZero.ofField

theorem right_divisible_except :
    Binary.Except.RightDivisible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_rightDivisible ExceptZero.ofField

theorem inversible_except :
    Binary.Except.Inversible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_inversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem weakly_inversible_except :
    Binary.Except.WeaklyInversible ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) 0 :=
  ExceptZero.mul_weaklyInversible (fun _ => mul_inv_cancel₀) (fun _ => inv_mul_cancel₀)

theorem torsion_free : ¬ Binary.TorsionFree ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Torsion.minus (R := Quaternion ℝ) (Torsion.minus_ne fun h => by
    have h : (2 : ℝ) • (1 : Quaternion ℝ) = 0 := by rw [two_smul]; exact h
    exact (smul_ne_zero two_ne_zero one_ne_zero) h)

theorem radicable : Binary.Radicable ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Radicable.hypercomplex (i := (⟨0, 1, 0, 0⟩ : Quaternion ℝ)) (by ext <;> simp)

private def turned (a : Quaternion ℝ) : Quaternion ℝ := ⟨a.re, -a.imI, -a.imJ, a.imK⟩
private theorem back (a : Quaternion ℝ) : turned (turned a) = a := by ext <;> simp [turned]
private theorem turned_mul (a b : Quaternion ℝ) : turned (a * b) = turned a * turned b := by ext <;> simp [turned] <;> ring
private theorem moves : turned ⟨0, 1, 0, 0⟩ ≠ ⟨0, 1, 0, 0⟩ := fun h => by
  have h : (-1 : ℝ) = 1 := congrArg (·.imI) h
  norm_num at h

theorem rigid : ¬ Binary.Rigid ((· * ·) : Quaternion ℝ → Quaternion ℝ → Quaternion ℝ) :=
  Symmetries.not_rigid turned back turned_mul moves

end binary.quaternion.mul
