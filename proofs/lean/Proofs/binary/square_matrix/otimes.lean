import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Generic
import Odbas.Matrices
import Odbas.Radicable
import Odbas.Symmetries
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

theorem rigid :
    ¬ ∀ (n : ℕ) [NeZero n], Binary.Rigid ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h => Symmetries.not_rigid (fun a => !![0, 1; 1, 0] * a * !![0, 1; 1, 0])
    (fun a => by
      have s : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by rw [Matrix.one_fin_two]; simp
      rw [← mul_assoc, ← mul_assoc, s, one_mul, mul_assoc, s, mul_one])
    (fun a b => by
      have s : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by rw [Matrix.one_fin_two]; simp
      have t (x : Matrix (Fin 2) (Fin 2) ℝ) : !![0, 1; 1, 0] * (!![0, 1; 1, 0] * x) = x := by rw [← mul_assoc, s, one_mul]
      simp only [mul_assoc, t])
    (a := (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) (fun e => by
      have e := congrFun (congrFun e 0) 0
      simp at e) (h 2)

theorem regular :
    ∀ (n : ℕ) [NeZero n], Binary.Regular ((· * ·) : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun n _ a => by
  -- a goes back from its image to some of what it came from
  let f := Matrix.toLin' a
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
  obtain ⟨k, hk⟩ := g.exists_extend
  have key : f ∘ₗ k ∘ₗ f = f := by
    refine LinearMap.ext fun v => funext fun i => ?_
    have e : k (f v) = g ⟨f v, v, rfl⟩ := LinearMap.congr_fun hk ⟨f v, v, rfl⟩
    have := congrArg Subtype.val (LinearMap.congr_fun hg ⟨f v, v, rfl⟩)
    show f (k (f v)) i = f v i
    rw [e]; exact congrFun this i
  refine ⟨LinearMap.toMatrix' k, ?_⟩
  have := congrArg LinearMap.toMatrix' key
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] at this
  show a * _ * a = a; rw [mul_assoc]; exact this

end binary.square_matrix.otimes
