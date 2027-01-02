import Odbas
import Proofs.unary.vector.id

/-! (ℝ⁴, id) -/

namespace unary.vector_4.id
open Odbas

theorem well_defined : Unary.WellDefined (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  unary.vector.id.well_defined 4

theorem closed : Unary.Closed (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  unary.vector.id.closed 4

theorem has_fixed_point : Unary.HasFixedPoint (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  unary.vector.id.has_fixed_point 4

theorem identity : Unary.Identity (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  unary.vector.id.identity 4

theorem constant : ¬ Unary.Constant (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  unary.vector.id.constant 4

theorem unipotent : ¬ Unary.Unipotent (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :=
  unary.vector.id.unipotent 4

end unary.vector_4.id
