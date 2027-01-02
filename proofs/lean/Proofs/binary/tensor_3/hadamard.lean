import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℝ^{m×n×o}, ⊙) -/

namespace binary.tensor_3.hadamard
open Odbas
variable (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_closed (R := Fin m → Fin n → Fin o → ℝ)

theorem unital :
    Binary.Unital ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_unital (R := Fin m → Fin n → Fin o → ℝ)

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_leftInversible (R := Fin m → Fin n → Fin o → ℝ)

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_rightInversible (R := Fin m → Fin n → Fin o → ℝ)

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_leftCancellative (R := Fin m → Fin n → Fin o → ℝ)

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_rightCancellative (R := Fin m → Fin n → Fin o → ℝ)

theorem associative :
    Binary.Associative ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_associative (R := Fin m → Fin n → Fin o → ℝ)

theorem commutative :
    Binary.Commutative ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_commutative (R := Fin m → Fin n → Fin o → ℝ)

theorem absorbant :
    Binary.Absorbant ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_absorbant (R := Fin m → Fin n → Fin o → ℝ)

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_idempotent (R := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 2) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_unipotent (R := Fin m → Fin n → Fin o → ℝ)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_leftZeropotent (R := Fin m → Fin n → Fin o → ℝ)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_rightZeropotent (R := Fin m → Fin n → Fin o → ℝ)

theorem well_defined :
    Binary.WellDefined ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_wellDefined (R := Fin m → Fin n → Fin o → ℝ)

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_leftUnar (R := Fin m → Fin n → Fin o → ℝ)

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_rightUnar (R := Fin m → Fin n → Fin o → ℝ)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_leftAutodistributive (R := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 2) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  Generic.mul_not_rightAutodistributive (R := Fin m → Fin n → Fin o → ℝ) (x := fun _ _ _ => 2) fun h => absurd (congrFun (congrFun (congrFun h 0) 0) 0) (by norm_num)

theorem regular :
    Binary.Regular ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun a =>
  ⟨fun i j k => (a i j k)⁻¹, funext fun i => funext fun j => funext fun k => by
    show a i j k * (a i j k)⁻¹ * a i j k = a i j k
    by_cases h : a i j k = 0 <;> simp [h]⟩

theorem torsion_free :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Binary.TorsionFree ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun m n o _ _ _ => Torsion.minus (R := Fin m → Fin n → Fin o → ℝ) fun h => by have h : (-1 : ℝ) = 1 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num at h

theorem radicable :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Binary.Radicable ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun m n o _ _ _ => Radicable.not_square (a := fun _ _ _ => -1) fun x h => by
    have h : x 0 0 0 * x 0 0 0 = -1 := congrFun (congrFun (congrFun h 0 ) 0 ) 0
    nlinarith [mul_self_nonneg (x 0 0 0)]

theorem rigid :
    ∀ (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o], ¬ Binary.Rigid ((· * ·) : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun m n o _ _ _ => Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := fun _ _ _ => 2) fun h => by
    have h := congrFun (congrFun (congrFun h 0) 0) 0
    norm_num at h

end binary.tensor_3.hadamard
