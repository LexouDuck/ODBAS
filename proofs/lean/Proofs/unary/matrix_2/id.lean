import Odbas
import Proofs.unary.square_matrix.id

/-! (ℝ^{2×2}, id) -/

namespace unary.matrix_2.id
open Odbas

theorem well_defined : Unary.WellDefined (id : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  unary.square_matrix.id.well_defined 2

theorem closed : Unary.Closed (id : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  unary.square_matrix.id.closed 2

theorem has_fixed_point :
    Unary.HasFixedPoint (id : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  unary.square_matrix.id.has_fixed_point 2

theorem identity : Unary.Identity (id : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  unary.square_matrix.id.identity 2

theorem constant : ¬ Unary.Constant (id : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  unary.square_matrix.id.constant 2

theorem unipotent : ¬ Unary.Unipotent (id : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  unary.square_matrix.id.unipotent 2

end unary.matrix_2.id
