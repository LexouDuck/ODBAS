import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NormNum
import Odbas

/-! (SO(n), id) -/

namespace unary.special_orthogonal.id
open Odbas

/-- A quarter turn in space. -/
private noncomputable def x : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]⟩
private theorem ne : x ≠ 1 := fun h => by
  have h := congrFun (congrFun (congrArg Subtype.val h) 1) 1; simp [x] at h

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Unary.WellDefined (id : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => fun _ _ h => h

theorem closed :
    ∀ (n : ℕ) [NeZero n], Unary.Closed (id : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    ∀ (n : ℕ) [NeZero n], Unary.HasFixedPoint (id : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => ⟨1, rfl⟩

theorem identity :
    ∀ (n : ℕ) [NeZero n], Unary.Identity (id : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun _ _ => fun _ => rfl

theorem constant :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Constant (id : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => ne (h 3 (x) (1))

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Unipotent (id : Matrix.specialOrthogonalGroup (Fin n) ℝ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  fun h => ne (h 3 (x) (1))

end unary.special_orthogonal.id
