import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Matrices
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.Torsion

/-! (ℝ^{m×n}, ⊙) -/

namespace binary.matrix.hadamard
open Odbas
variable (m n : ℕ) [NeZero m] [NeZero n]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_closed (R := Fin m → Fin n → ℝ)

theorem unital :
    Binary.Unital (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_unital (R := Fin m → Fin n → ℝ)

theorem left_inversible :
    ¬ Binary.LeftInversible (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_leftInversible (R := Fin m → Fin n → ℝ)

theorem right_inversible :
    ¬ Binary.RightInversible (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_rightInversible (R := Fin m → Fin n → ℝ)

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_leftCancellative (R := Fin m → Fin n → ℝ)

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_rightCancellative (R := Fin m → Fin n → ℝ)

theorem associative :
    Binary.Associative (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_associative (R := Fin m → Fin n → ℝ)

theorem commutative :
    Binary.Commutative (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_commutative (R := Fin m → Fin n → ℝ)

theorem absorbant :
    Binary.Absorbant (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_absorbant (R := Fin m → Fin n → ℝ)

theorem idempotent :
    ¬ Binary.Idempotent (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_idempotent (R := Fin m → Fin n → ℝ) (x := fun _ _ => 2) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_unipotent (R := Fin m → Fin n → ℝ)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_leftZeropotent (R := Fin m → Fin n → ℝ)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_rightZeropotent (R := Fin m → Fin n → ℝ)

theorem well_defined :
    Binary.WellDefined (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_wellDefined (R := Fin m → Fin n → ℝ)

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_leftUnar (R := Fin m → Fin n → ℝ)

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_rightUnar (R := Fin m → Fin n → ℝ)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_leftAutodistributive (R := Fin m → Fin n → ℝ) (x := fun _ _ => 2) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  Generic.mul_not_rightAutodistributive (R := Fin m → Fin n → ℝ) (x := fun _ _ => 2) fun h => absurd (congrFun (congrFun h 0) 0) (by norm_num)

theorem regular :
    Binary.Regular (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun a =>
  ⟨Matrix.of fun i j => (a i j)⁻¹, funext fun i => funext fun j => by
    show a i j * (a i j)⁻¹ * a i j = a i j
    by_cases h : a i j = 0 <;> simp [h]⟩

theorem torsion_free :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Binary.TorsionFree (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun m n _ _ => Torsion.minus (R := Fin m → Fin n → ℝ) fun h => by have h : (-1 : ℝ) = 1 := congrFun (congrFun h 0) 0; norm_num at h

theorem radicable :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Binary.Radicable (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun m n _ _ => Radicable.not_square (a := fun _ _ => -1) fun x h => by
    have h : x 0 0 * x 0 0 = -1 := congrFun (congrFun h 0 ) 0
    nlinarith [mul_self_nonneg (x 0 0)]

theorem rigid :
    ∀ (m n : ℕ) [NeZero m] [NeZero n], ¬ Binary.Rigid (Odbas.Matrices.hadamard : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun m n _ _ => Symmetries.not_rigid (fun a i j => (a i j)⁻¹) (fun a => by ext i j; exact inv_inv _) (fun a b => by ext i j; exact mul_inv _ _) (a := fun _ _ => 2) fun h => by
    have h := congrFun (congrFun h 0) 0
    norm_num at h

end binary.matrix.hadamard
