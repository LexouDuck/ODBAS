import Odbas

/-! (Σ₁*, id) -/

namespace unary.string_1.id
open Odbas

private theorem two : ([] : List (Fin 1)) ≠ [0] := nofun

theorem well_defined : Unary.WellDefined (id : List (Fin 1) → List (Fin 1)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : List (Fin 1) → List (Fin 1)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : List (Fin 1) → List (Fin 1)) :=
  ⟨[], rfl⟩

theorem identity : Unary.Identity (id : List (Fin 1) → List (Fin 1)) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : List (Fin 1) → List (Fin 1)) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : List (Fin 1) → List (Fin 1)) :=
  fun h => two (h _ _)

end unary.string_1.id
