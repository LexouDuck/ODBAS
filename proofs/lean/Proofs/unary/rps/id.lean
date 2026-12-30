import Odbas

/-! (RPS, id) -/

namespace unary.rps.id
open Odbas

private theorem two : (.rock : Odbas.Hand) ≠ .paper := by decide

theorem well_defined : Unary.WellDefined (id : Odbas.Hand → Odbas.Hand) := fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Hand → Odbas.Hand) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.Hand → Odbas.Hand) :=
  ⟨.rock, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Hand → Odbas.Hand) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Hand → Odbas.Hand) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.Hand → Odbas.Hand) :=
  fun h => two (h _ _)

end unary.rps.id
