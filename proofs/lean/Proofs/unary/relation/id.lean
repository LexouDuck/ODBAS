import Odbas
import Odbas.TableFacts

/-! (R, id) -/

namespace unary.relation.id
open Odbas

private theorem two : (Table.unit : Odbas.Table) ≠ Table.blank ∅ := by decide

theorem well_defined : Unary.WellDefined (id : Odbas.Table → Odbas.Table) := fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Table → Odbas.Table) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.Table → Odbas.Table) :=
  ⟨Table.unit, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Table → Odbas.Table) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Table → Odbas.Table) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.Table → Odbas.Table) :=
  fun h => two (h _ _)

end unary.relation.id
