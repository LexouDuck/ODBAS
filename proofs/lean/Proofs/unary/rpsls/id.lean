import Odbas

/-! (RPSLS, id) -/

namespace unary.rpsls.id
open Odbas

private theorem two : (.rock : Odbas.Hand5) ≠ .paper := by decide

theorem well_defined : Unary.WellDefined (id : Odbas.Hand5 → Odbas.Hand5) := fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Hand5 → Odbas.Hand5) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.Hand5 → Odbas.Hand5) :=
  ⟨.rock, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Hand5 → Odbas.Hand5) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Hand5 → Odbas.Hand5) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.Hand5 → Odbas.Hand5) :=
  fun h => two (h _ _)

end unary.rpsls.id
