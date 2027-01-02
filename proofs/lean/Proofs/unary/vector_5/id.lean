import Odbas
import Proofs.unary.vector.id

/-! (ℝ⁵, id) -/

namespace unary.vector_5.id
open Odbas

theorem well_defined : Unary.WellDefined (id : (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  unary.vector.id.well_defined 5

theorem closed : Unary.Closed (id : (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  unary.vector.id.closed 5

theorem has_fixed_point : Unary.HasFixedPoint (id : (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  unary.vector.id.has_fixed_point 5

theorem identity : Unary.Identity (id : (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  unary.vector.id.identity 5

theorem constant : ¬ Unary.Constant (id : (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  unary.vector.id.constant 5

theorem unipotent : ¬ Unary.Unipotent (id : (Fin 5 → ℝ) → (Fin 5 → ℝ)) :=
  unary.vector.id.unipotent 5

end unary.vector_5.id
