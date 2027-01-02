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

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (id : ℂ → ℂ) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => rfl) fun n => by simp))

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (id : ℂ → ℂ) :=
  FarAway.line 1 0 (by norm_num) rfl (.of_forall fun a => by simp)

end unary.complex.pos
