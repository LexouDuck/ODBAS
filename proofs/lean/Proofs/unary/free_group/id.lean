import Mathlib.GroupTheory.FreeGroup.Basic
import Odbas

/-! (F₂, id) -/

namespace unary.free_group.id
open Odbas

private theorem ne : FreeGroup.of true ≠ FreeGroup.of false := fun h =>
  absurd (FreeGroup.of_injective h) (by decide)

theorem well_defined : Unary.WellDefined (id : FreeGroup Bool → FreeGroup Bool) := fun _ _ h => h

theorem closed : Unary.Closed (id : FreeGroup Bool → FreeGroup Bool) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : FreeGroup Bool → FreeGroup Bool) :=
  ⟨FreeGroup.of false, rfl⟩

theorem identity : Unary.Identity (id : FreeGroup Bool → FreeGroup Bool) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : FreeGroup Bool → FreeGroup Bool) :=
  fun h => ne (h (FreeGroup.of true) (FreeGroup.of false))

theorem unipotent : ¬ Unary.Unipotent (id : FreeGroup Bool → FreeGroup Bool) :=
  fun h => ne (h (FreeGroup.of true) (FreeGroup.of false))

end unary.free_group.id
