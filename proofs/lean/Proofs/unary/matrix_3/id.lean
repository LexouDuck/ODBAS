import Odbas
import Proofs.unary.square_matrix.id

/-! (ℝ^{3×3}, id) -/

namespace unary.matrix_3.id
open Odbas

theorem well_defined : Unary.WellDefined (id : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  unary.square_matrix.id.well_defined 3

theorem closed : Unary.Closed (id : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  unary.square_matrix.id.closed 3

theorem has_fixed_point :
    Unary.HasFixedPoint (id : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  unary.square_matrix.id.has_fixed_point 3

theorem identity : Unary.Identity (id : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  unary.square_matrix.id.identity 3

theorem constant : ¬ Unary.Constant (id : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  unary.square_matrix.id.constant 3

theorem unipotent : ¬ Unary.Unipotent (id : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  unary.square_matrix.id.unipotent 3

end unary.matrix_3.id
