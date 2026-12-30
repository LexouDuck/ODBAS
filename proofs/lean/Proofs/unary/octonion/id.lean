import Odbas
import Odbas.Octonions

/-! (𝕆, id) -/

namespace unary.octonion.id
open Odbas

private theorem two : (0 : Odbas.Octonion) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : Odbas.Octonion → Odbas.Octonion) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Octonion → Odbas.Octonion) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.Octonion → Odbas.Octonion) :=
  ⟨0, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Octonion → Odbas.Octonion) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Octonion → Odbas.Octonion) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.Octonion → Odbas.Octonion) :=
  fun h => two (h _ _)

end unary.octonion.id
