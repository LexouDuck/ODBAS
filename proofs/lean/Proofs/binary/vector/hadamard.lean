import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℝⁿ, ⊙) -/

namespace binary.vector.hadamard
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed : Binary.Closed ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_closed (R := Fin n → ℝ)

theorem unital : Binary.Unital ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_unital (R := Fin n → ℝ)

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_leftInversible (R := Fin n → ℝ)

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_rightInversible (R := Fin n → ℝ)

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_leftCancellative (R := Fin n → ℝ)

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_rightCancellative (R := Fin n → ℝ)

theorem associative : Binary.Associative ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_associative (R := Fin n → ℝ)

theorem commutative : Binary.Commutative ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_commutative (R := Fin n → ℝ)

theorem absorbant : Binary.Absorbant ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_absorbant (R := Fin n → ℝ)

theorem idempotent : ¬ Binary.Idempotent ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_idempotent (R := Fin n → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h 0) (by norm_num)

theorem unipotent : ¬ Binary.Unipotent ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_unipotent (R := Fin n → ℝ)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_leftZeropotent (R := Fin n → ℝ)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_rightZeropotent (R := Fin n → ℝ)

theorem well_defined : Binary.WellDefined ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_wellDefined (R := Fin n → ℝ)

theorem left_unar : ¬ Binary.LeftUnar ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_leftUnar (R := Fin n → ℝ)

theorem right_unar : ¬ Binary.RightUnar ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_rightUnar (R := Fin n → ℝ)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_leftAutodistributive (R := Fin n → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h 0) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  Generic.mul_not_rightAutodistributive (R := Fin n → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h 0) (by norm_num)

theorem regular : Binary.Regular ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) := fun a =>
  ⟨fun i => (a i)⁻¹, funext fun i => by
    show a i * (a i)⁻¹ * a i = a i
    by_cases h : a i = 0 <;> simp [h]⟩

theorem torsion_free :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.TorsionFree ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  fun n _ => Torsion.minus (R := Fin n → ℝ) fun h => by have h : (-1 : ℝ) = 1 := congrFun h 0; norm_num at h

theorem radicable :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.Radicable ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  fun n _ => Radicable.not_square (a := fun _ => -1) fun x h => by
    have h : x 0 * x 0 = -1 := congrFun h 0
    nlinarith [mul_self_nonneg (x 0)]

theorem rigid :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.Rigid ((· * ·) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :=
  fun n _ => Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := fun _ => 2) fun h => by
    have h := congrFun h 0
    norm_num at h

end binary.vector.hadamard
