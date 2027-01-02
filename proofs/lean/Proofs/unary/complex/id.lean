import Mathlib.Basic.Complex.Basic
import Odbas
import Odbas.ComplexAsymptotes
import Odbas.FarAway

/-! (ℂ, id) -/

namespace unary.complex.id
open Odbas

private theorem two : (0 : ℂ) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : ℂ → ℂ) := fun _ _ h => h

theorem closed : Unary.Closed (id : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ℂ → ℂ) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : ℂ → ℂ) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : ℂ → ℂ) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : ℂ → ℂ) := fun h => two (h _ _)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : ℂ → ℂ) :=
  FarAway.continuous continuous_id

end unary.complex.id
