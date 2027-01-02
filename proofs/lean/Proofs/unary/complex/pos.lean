import Odbas.ComplexAsymptotes
import Odbas.FarAway
import Odbas.Functions

/-! (ℂ, +…) -/

namespace unary.complex.pos
open Odbas

theorem closed : Odbas.Unary.Closed (id : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (id : ℂ → ℂ) := ⟨0, rfl⟩

theorem identity : Odbas.Unary.Identity (id : ℂ → ℂ) := fun _ => rfl

theorem constant : ¬ Odbas.Unary.Constant (id : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem unipotent : ¬ Odbas.Unary.Unipotent (id : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (id : ℂ → ℂ) := fun _ _ h => by rw [h]

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : ℂ → ℂ) :=
  FarAway.continuous continuous_id

end unary.complex.pos
