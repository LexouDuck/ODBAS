import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Odbas
import Odbas.Matrices

/-! (ℝ^{m×n}, id) -/

namespace unary.matrix.id
open Odbas
variable (m n : ℕ) [NeZero m] [NeZero n]
set_option linter.unusedSectionVars false

private theorem two : (0 : Matrix (Fin m) (Fin n) ℝ) ≠ .of fun _ _ => 1 := fun h => by
  simpa using congrFun (congrFun h 0) 0

theorem well_defined :
    Unary.WellDefined (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  ⟨0, rfl⟩

theorem identity :
    Unary.Identity (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ => rfl

theorem constant :
    ¬ Unary.Constant (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun h => two _ _ (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun h => two _ _ (h _ _)

end unary.matrix.id
