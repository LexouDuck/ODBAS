import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic
import Odbas.Radicable
import Odbas.Symmetries
import Proofs.binary.square_matrix.otimes

/-! (ℝ^{3×3}, ⊗) -/

namespace binary.matrix_3.otimes
open Odbas

theorem closed :
    Binary.Closed ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.closed 3

theorem unital :
    Binary.Unital ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.unital 3

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.left_inversible 3

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.right_inversible 3

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.left_cancellative 3

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.right_cancellative 3

theorem associative :
    Binary.Associative ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.associative 3

theorem absorbant :
    Binary.Absorbant ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.absorbant 3

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.idempotent 3

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.unipotent 3

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.left_zeropotent 3

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.right_zeropotent 3

theorem well_defined :
    Binary.WellDefined ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.well_defined 3

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.left_unar 3

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.right_unar 3

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.left_autodistributive 3

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.right_autodistributive 3

theorem commutative :
    ¬ Binary.Commutative ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  fun h =>
  absurd (congrFun (congrFun (h !![0, 1, 0; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 0, 0]) 0) 0) (by simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem left_semimedial :
    ¬ Binary.LeftSemimedial ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  fun h =>
  absurd (congrFun (congrFun (h !![0, 1, 0; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 0, 0]) 0) 0) (by simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem right_semimedial :
    ¬ Binary.RightSemimedial ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  fun h =>
  absurd (congrFun (congrFun (h !![0, 1, 0; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 0, 0]) 1) 1) (by simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  fun h => by
  -- these are two pseudo-inverses of the same matrix
  obtain ⟨x, _, u⟩ := h !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  have e := (u !![1, 0, 0; 0, 0, 0; 0, 0, 0] (by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]))).trans (u !![1, 1, 0; 0, 0, 0; 0, 0, 0] (by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]))).symm
  exact absurd (congrFun (congrFun e 0) 1) (by simp)

theorem centerless :
    ¬ Binary.Centerless ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  Generic.mul_not_centerless

theorem torsion_free :
    ¬ Binary.TorsionFree ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.torsion_free 3

theorem radicable :
    ¬ Binary.Radicable ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  Radicable.not_square (a := (!![-1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)) fun x e => by
    -- the determinant would be a square, and it is −1
    have e := congrArg Matrix.det (show x * x = _ from e)
    rw [Matrix.det_mul] at e
    have d : Matrix.det (!![-1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) = -1 := by simp [Matrix.det_fin_three]
    rw [d] at e; nlinarith [mul_self_nonneg x.det]

theorem rigid :
    ¬ Binary.Rigid ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  Symmetries.not_rigid (fun a => !![0, 1, 0; 1, 0, 0; 0, 0, 1] * a * !![0, 1, 0; 1, 0, 0; 0, 0, 1])
    (fun a => by
      have s : (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * !![0, 1, 0; 1, 0, 0; 0, 0, 1] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
      rw [← mul_assoc, ← mul_assoc, s, one_mul, mul_assoc, s, mul_one])
    (fun a b => by
      have s : (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * !![0, 1, 0; 1, 0, 0; 0, 0, 1] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
      have t (x : Matrix (Fin 3) (Fin 3) ℝ) : !![0, 1, 0; 1, 0, 0; 0, 0, 1] * (!![0, 1, 0; 1, 0, 0; 0, 0, 1] * x) = x := by rw [← mul_assoc, s, one_mul]
      simp only [mul_assoc, t])
    (a := (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)) fun e => by
      have e := congrFun (congrFun e 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_succ] at e

theorem regular :
    Binary.Regular ((· * ·) : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  binary.square_matrix.otimes.regular 3

end binary.matrix_3.otimes
