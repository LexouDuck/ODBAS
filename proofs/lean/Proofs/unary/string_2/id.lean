import Odbas

/-! (Σ₂*, id) -/

namespace unary.string_2.id
open Odbas

private theorem two : ([] : List (Fin 2)) ≠ [0] := nofun

theorem well_defined : Unary.WellDefined (id : List (Fin 2) → List (Fin 2)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : List (Fin 2) → List (Fin 2)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : List (Fin 2) → List (Fin 2)) :=
  ⟨[], rfl⟩

theorem identity : Unary.Identity (id : List (Fin 2) → List (Fin 2)) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : List (Fin 2) → List (Fin 2)) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : List (Fin 2) → List (Fin 2)) :=
  fun h => two (h _ _)

end unary.string_2.id
