import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas

/-! (𝔹, id) -/

namespace unary.bool.id
open Odbas

private theorem two : (true : Bool) ≠ false := by decide

theorem well_defined : Unary.WellDefined (id : Bool → Bool) := fun _ _ h => h

theorem closed : Unary.Closed (id : Bool → Bool) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Bool → Bool) := ⟨true, rfl⟩

theorem identity : Unary.Identity (id : Bool → Bool) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Bool → Bool) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Bool → Bool) := fun h => two (h _ _)

theorem decreasing : ¬ Unary.Decreasing (id : Bool → Bool) :=
  fun h => absurd (h false true (by decide)) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (id : Bool → Bool) :=
  fun h => absurd (h false true (by decide)) (by decide)

theorem bounded : Unary.Bounded (id : Bool → Bool) :=
  by decide

end unary.bool.id
