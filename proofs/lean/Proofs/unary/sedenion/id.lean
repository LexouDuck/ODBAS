import Odbas
import Odbas.Octonions

/-! (𝕊, id) -/

namespace unary.sedenion.id
open Odbas

private theorem two : (0 : Odbas.Sedenion) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : Odbas.Sedenion → Odbas.Sedenion) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Sedenion → Odbas.Sedenion) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.Sedenion → Odbas.Sedenion) :=
  ⟨0, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Sedenion → Odbas.Sedenion) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.Sedenion → Odbas.Sedenion) :=
  fun h => two (h _ _)

end unary.sedenion.id
