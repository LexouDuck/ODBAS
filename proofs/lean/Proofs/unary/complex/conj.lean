import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.FarAway
import Odbas.Functions
import Odbas.Steepness
import Odbas.Twice

/-! (ℂ, ¯) -/

namespace unary.complex.conj
open Odbas

theorem closed : Odbas.Unary.Closed (star : ℂ → ℂ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (star : ℂ → ℂ) := ⟨0, star_zero ℂ⟩

theorem identity : ¬ Odbas.Unary.Identity (star : ℂ → ℂ) := fun h => by
  have := congrArg Complex.im (h Complex.I); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (star : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem involutive : Odbas.Unary.Involutive (star : ℂ → ℂ) := star_star

theorem idempotent : ¬ Odbas.Unary.Idempotent (star : ℂ → ℂ) := fun h => by
  have := congrArg Complex.im (h Complex.I); norm_num at this

theorem unipotent : ¬ Odbas.Unary.Unipotent (star : ℂ → ℂ) := fun h => by
  have := congrArg Complex.re (h 0 1); norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (star : ℂ → ℂ) := fun _ _ h => by rw [h]

theorem additive : Odbas.Unary.Additive (star : ℂ → ℂ) := star_add

theorem multiplicative : Odbas.Unary.Multiplicative (star : ℂ → ℂ) :=
  fun a b => map_mul (starRingEnd ℂ) a b

theorem continuous : Odbas.Unary.Continuous (star : ℂ → ℂ) := Complex.continuous_conj

theorem differentiable : ¬ Odbas.Unary.Differentiable (star : ℂ → ℂ) :=
  Odbas.Functions.two_slopes (star_zero ℂ) one_ne_zero Complex.I_ne_zero
    (c := 1) (d := -1) (fun r _ => by simp) (fun r _ => by simp) (by norm_num)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (star : ℂ → ℂ) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem isometry : Unary.Isometry (star : ℂ → ℂ) :=
  Steepness.isometry fun a b => Complex.dist_conj_conj a b

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (star : ℂ → ℂ) :=
  FarAway.continuous continuous_star

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (star : ℂ → ℂ) :=
  FarAway.total_h (FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.away fun n => (Complex.norm_natCast n).ge) (fun n => Complex.conj_natCast n) fun n => by simp))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (star : ℂ → ℂ) :=
  FarAway.total_o (FarAway.not_oblique_complex (FarAway.slopes_on FarAway.self FarAway.complex_far 1 (-1) (by norm_num) 0 (fun n => n) (fun n => n) (fun n => n * Complex.I) (fun n => -(n * Complex.I))
    (FarAway.away fun n => by simp) (FarAway.away fun n => by simp) (fun n => by simp [PartialUnary.graph]) (fun n => by simp [PartialUnary.graph])
    (fun n => by simp) fun n => by simp))

end unary.complex.conj
