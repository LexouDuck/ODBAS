import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Odbas
import Odbas.Matrices

/-! (ℝ^{n×n}, id) -/

namespace unary.square_matrix.id
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

private theorem two : (0 : Matrix (Fin n) (Fin n) ℝ) ≠ 1 := zero_ne_one

theorem well_defined :
    Unary.WellDefined (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  ⟨0, rfl⟩

theorem identity :
    Unary.Identity (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun _ => rfl

theorem constant :
    ¬ Unary.Constant (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h => two _ (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
  fun h => two _ (h _ _)

end unary.square_matrix.id
