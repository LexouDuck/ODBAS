import Odbas.UnitOctonions
import Odbas

/-! (𝕊⁷, id) -/

namespace unary.octonion_unit.id
open Odbas

theorem well_defined : Unary.WellDefined (id : Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.UnitOctonion → Odbas.UnitOctonion) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  ⟨1, rfl⟩

theorem identity : Unary.Identity (id : Odbas.UnitOctonion → Odbas.UnitOctonion) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => UnitOctonion.i_one (h (UnitOctonion.i) (1))

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.UnitOctonion → Odbas.UnitOctonion) :=
  fun h => UnitOctonion.i_one (h (UnitOctonion.i) (1))

end unary.octonion_unit.id
