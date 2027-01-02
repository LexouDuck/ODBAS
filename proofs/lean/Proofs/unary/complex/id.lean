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

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (id : ℂ → ℂ) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => rfl) fun n => by simp))

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (id : ℂ → ℂ) :=
  FarAway.line 1 0 (by norm_num) rfl (.of_forall fun a => by simp)

end unary.complex.id
