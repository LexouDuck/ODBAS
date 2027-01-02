import Odbas
import Proofs.unary.vector.id

/-! (ℝ³, id) -/

namespace unary.vector_3.id
open Odbas

theorem well_defined : Unary.WellDefined (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  unary.vector.id.well_defined 3

theorem closed : Unary.Closed (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  unary.vector.id.closed 3

theorem has_fixed_point : Unary.HasFixedPoint (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  unary.vector.id.has_fixed_point 3

theorem identity : Unary.Identity (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  unary.vector.id.identity 3

theorem constant : ¬ Unary.Constant (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  unary.vector.id.constant 3

theorem unipotent : ¬ Unary.Unipotent (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  unary.vector.id.unipotent 3

end unary.vector_3.id
