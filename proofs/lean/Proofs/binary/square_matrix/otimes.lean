import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Generic
import Odbas.Matrices
import Odbas.Radicable
import Odbas.Torsion

/-! (ℝ^{n×n}, ⊗) -/

namespace binary.square_matrix.otimes
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem closed :
    Binary.Closed ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_closed

theorem unital :
    Binary.Unital ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_unital

theorem left_inversible :
    ¬ Binary.LeftInversible ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_leftInversible

theorem right_inversible :
    ¬ Binary.RightInversible ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_rightInversible

theorem left_cancellative :
    ¬ Binary.LeftCancellative ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_leftCancellative

theorem right_cancellative :
    ¬ Binary.RightCancellative ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_rightCancellative

theorem associative :
    Binary.Associative ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_associative

theorem absorbant :
    Binary.Absorbant ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_absorbant

theorem idempotent :
    ¬ Binary.Idempotent ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_idempotent (x := Matrix.diagonal fun _ => 2)
    fun h => absurd (congrFun (congrFun h 0) 0) (by simp)

theorem unipotent :
    ¬ Binary.Unipotent ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_unipotent

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_leftZeropotent

theorem right_zeropotent :
    ¬ Binary.RightZeropotent ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_rightZeropotent

theorem well_defined :
    Binary.WellDefined ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_wellDefined

theorem left_unar :
    ¬ Binary.LeftUnar ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_leftUnar

theorem right_unar :
    ¬ Binary.RightUnar ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_rightUnar

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_leftAutodistributive (x := Matrix.diagonal fun _ => 2)
    fun h => absurd (congrFun (congrFun h 0) 0) (by simp)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  Generic.mul_not_rightAutodistributive (x := Matrix.diagonal fun _ => 2)
    fun h => absurd (congrFun (congrFun h 0) 0) (by simp)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Commutative ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h =>
  absurd (congrFun (congrFun (h 2 !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0) (by simp)

theorem left_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.LeftSemimedial ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h =>
  absurd (congrFun (congrFun (h 2 !![0, 1; 0, 0] !![0, 0; 1, 0] !![0, 0; 1, 0]) 0) 0) (by simp)

theorem right_semimedial :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.RightSemimedial ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h =>
  absurd (congrFun (congrFun (h 2 !![0, 1; 0, 0] !![0, 0; 1, 0] !![0, 0; 1, 0]) 1) 1) (by simp)

theorem uniquely_regular :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.UniquelyRegular ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h => by
  -- these are two pseudo-inverses of the same matrix
  obtain ⟨x, _, u⟩ := h 2 !![1, 0; 0, 0]
  have e := (u !![1, 0; 0, 0] (by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp))).trans (u !![1, 1; 0, 0] (by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp))).symm
  exact absurd (congrFun (congrFun e 0) 1) (by simp)

theorem centerless :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Centerless ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h =>
  Generic.mul_not_centerless (h 1)

theorem torsion_free :
    ∀ (n : ℕ) [NeZero n], ¬ Binary.TorsionFree ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun n _ => Torsion.minus (R := Matrix (Fin n) (Fin n) ℝ) fun h => by
    have h := congrFun (congrFun h 0) 0; rw [Matrix.neg_apply, Matrix.one_apply_eq] at h; norm_num at h

theorem radicable :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Radicable ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h => Radicable.not_square (a := (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun x e => by
    have e := congrFun (congrFun e 0) 0
    have e : (x * x) 0 0 = -1 := e.trans (by simp)
    rw [Matrix.mul_apply, Fin.sum_univ_one] at e
    nlinarith [mul_self_nonneg (x 0 0)]) (h 1)

end binary.square_matrix.otimes
