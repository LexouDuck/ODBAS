import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.Functions
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, |…|) -/

namespace unary.complex.abs
open Odbas

theorem closed : Odbas.Unary.Closed (fun z : ℂ => (‖z‖ : ℂ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun z : ℂ => (‖z‖ : ℂ)) := ⟨0, by simp⟩

theorem identity : ¬ Odbas.Unary.Identity (fun z : ℂ => (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h (-1)); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun z : ℂ => (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun z : ℂ => (‖z‖ : ℂ)) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun z : ℂ => (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun z : ℂ => (‖z‖ : ℂ)) := fun _ _ h => by rw [h]

theorem injective : ¬ Odbas.Unary.Injective (fun z : ℂ => (‖z‖ : ℂ)) :=
  fun h => h 1 (-1) (by norm_num) (by simp)

theorem even : Odbas.Unary.Even (fun z : ℂ => (‖z‖ : ℂ)) := fun a => by simp

theorem odd : ¬ Odbas.Unary.Odd (fun z : ℂ => (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 1); norm_num at this

theorem periodic : ¬ Odbas.Unary.Periodic (fun z : ℂ => (‖z‖ : ℂ)) :=
  fun ⟨p, n, h⟩ => n (by simpa using h 0)

theorem additive : ¬ Odbas.Unary.Additive (fun z : ℂ => (‖z‖ : ℂ)) := fun h => by
  have := congrArg Complex.re (h 1 (-1)); norm_num at this

theorem multiplicative : Odbas.Unary.Multiplicative (fun z : ℂ => (‖z‖ : ℂ)) :=
  fun a b => by simp

theorem continuous : Odbas.Unary.Continuous (fun z : ℂ => (‖z‖ : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_norm

theorem differentiable : ¬ Odbas.Unary.Differentiable (fun z : ℂ => (‖z‖ : ℂ)) :=
  Odbas.Functions.two_slopes (by simp) one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (c := 1) (d := -1) (fun r h => by simp [abs_of_pos h]) (fun r h => by simp [abs_of_pos h]) (by norm_num)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun z : ℂ => (‖z‖ : ℂ)) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun z : ℂ => (‖z‖ : ℂ)) :=
  SumsProducts.not_exponential (by simp) (1) (by simp)

theorem lipschitz : Unary.Lipschitz (fun z : ℂ => (‖z‖ : ℂ)) :=
  ComplexSlopes.abs

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun z : ℂ => (‖z‖ : ℂ)) :=
  FarAway.continuous (Complex.continuous_ofReal.comp continuous_norm)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun z : ℂ => (‖z‖ : ℂ)) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => by simp [PartialUnary.graph]) fun n => by simp))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun z : ℂ => (‖z‖ : ℂ)) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.slopes_on FarAway.self FarAway.complex_far 1 (-1) (by norm_num) 0 (fun n => n) (fun n => n) (fun n => -n) (fun n => n)
    (FarAway.away fun n => by simp) (FarAway.away fun n => by simp) (fun n => by simp [PartialUnary.graph]) (fun n => by simp [PartialUnary.graph])
    (fun n => by simp) fun n => by simp))

end unary.complex.abs
