import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℝ^{i₁×…×iₙ}, ⊙) -/

namespace binary.tensor_n.hadamard
open Odbas
variable (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_closed (R := (∀ k, Fin (i k)) → ℝ)

theorem unital :
    Binary.Unital ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_unital (R := (∀ k, Fin (i k)) → ℝ)

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_leftInversible (R := (∀ k, Fin (i k)) → ℝ)

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_rightInversible (R := (∀ k, Fin (i k)) → ℝ)

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_leftCancellative (R := (∀ k, Fin (i k)) → ℝ)

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_rightCancellative (R := (∀ k, Fin (i k)) → ℝ)

theorem associative :
    Binary.Associative ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_associative (R := (∀ k, Fin (i k)) → ℝ)

theorem commutative :
    Binary.Commutative ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_commutative (R := (∀ k, Fin (i k)) → ℝ)

theorem absorbant :
    Binary.Absorbant ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_absorbant (R := (∀ k, Fin (i k)) → ℝ)

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_idempotent (R := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_unipotent (R := (∀ k, Fin (i k)) → ℝ)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_leftZeropotent (R := (∀ k, Fin (i k)) → ℝ)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_rightZeropotent (R := (∀ k, Fin (i k)) → ℝ)

theorem well_defined :
    Binary.WellDefined ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_wellDefined (R := (∀ k, Fin (i k)) → ℝ)

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_leftUnar (R := (∀ k, Fin (i k)) → ℝ)

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_rightUnar (R := (∀ k, Fin (i k)) → ℝ)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_leftAutodistributive (R := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  Generic.mul_not_rightAutodistributive (R := (∀ k, Fin (i k)) → ℝ) (x := fun _ => 2) fun h => absurd (congrFun h fun _ => 0) (by norm_num)

theorem regular :
    Binary.Regular ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun a =>
  ⟨fun i => (a i)⁻¹, funext fun i => by
    show a i * (a i)⁻¹ * a i = a i
    by_cases h : a i = 0 <;> simp [h]⟩

theorem torsion_free :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Binary.TorsionFree ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun n i _ => Torsion.minus (R := (∀ k, Fin (i k)) → ℝ) fun h => by have h : (-1 : ℝ) = 1 := congrFun h 0; norm_num at h

theorem radicable :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Binary.Radicable ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun n i _ => Radicable.not_square (a := fun _ => -1) fun x h => by
    have h : x (fun _ => 0) * x (fun _ => 0) = -1 := congrFun h (fun _ => 0)
    nlinarith [mul_self_nonneg (x (fun _ => 0))]

theorem rigid :
    ∀ (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)], ¬ Binary.Rigid ((· * ·) : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun n i _ => Symmetries.not_rigid (·⁻¹) inv_inv mul_inv (a := fun _ => 2) fun h => by
    have h := congrFun h fun _ => 0
    norm_num at h

end binary.tensor_n.hadamard
