import Odbas
import Proofs.unary.vector.id

/-! (ℝ², id) -/

namespace unary.vector_2.id
open Odbas

theorem well_defined : Unary.WellDefined (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  unary.vector.id.well_defined 2

theorem closed : Unary.Closed (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  unary.vector.id.closed 2

theorem has_fixed_point : Unary.HasFixedPoint (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  unary.vector.id.has_fixed_point 2

theorem identity : Unary.Identity (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  unary.vector.id.identity 2

theorem constant : ¬ Unary.Constant (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  unary.vector.id.constant 2

theorem unipotent : ¬ Unary.Unipotent (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
  unary.vector.id.unipotent 2

end unary.vector_2.id
