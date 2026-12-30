import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.NormNum
import Odbas

/-! (GL(n,ℝ), id) -/

namespace unary.general_linear.id
open Odbas

/-- Twice the identity, which commutes with all the others. -/
private noncomputable def two (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℝ where
  val := (2 : ℝ) • 1
  inv := (1 / 2 : ℝ) • 1
  val_inv := by rw [smul_mul_smul_comm, one_mul]; norm_num
  inv_val := by rw [smul_mul_smul_comm, one_mul]; norm_num
private theorem ne : two 1 ≠ 1 := fun h => by
  have h := congrArg (fun m => m.val 0 0) h
  norm_num [two] at h

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Unary.WellDefined (id : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => fun _ _ h => h

theorem closed :
    ∀ (n : ℕ) [NeZero n], Unary.Closed (id : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    ∀ (n : ℕ) [NeZero n], Unary.HasFixedPoint (id : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => ⟨1, rfl⟩

theorem identity :
    ∀ (n : ℕ) [NeZero n], Unary.Identity (id : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun _ _ => fun _ => rfl

theorem constant :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Constant (id : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => ne (h 1 (two 1) (1))

theorem unipotent :
    ¬ ∀ (n : ℕ) [NeZero n], Unary.Unipotent (id : Matrix.GeneralLinearGroup (Fin n) ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  fun h => ne (h 1 (two 1) (1))

end unary.general_linear.id
