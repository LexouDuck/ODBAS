import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.ComplexAsymptotes
import Odbas.ComplexLogarithms
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.NearMisses
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, log₁₀) -/

namespace unary.complex.log10
open Odbas

theorem well_defined :
    PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.wellDefined

theorem injective :
    PartialUnary.Injective (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.injective ComplexLogarithms.ten

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.hasFixedPoint ComplexLogarithms.ten

theorem closed :
    ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.not_closed ComplexLogarithms.no

theorem closed_except :
    PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) 0 :=
  fun _ h => ⟨_, h, rfl⟩

theorem identity :
    ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.not_identity ComplexLogarithms.no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Domains.not_involutive ComplexLogarithms.no

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_antiIdentity ComplexLogarithms.ten

theorem constant :
    ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_constant ComplexLogarithms.ten

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_idempotent ComplexLogarithms.ten

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_unipotent ComplexLogarithms.ten

theorem potent :
    ¬ PartialUnary.Potent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_potent ComplexLogarithms.ten

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_surjective ComplexLogarithms.ten

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_periodic ComplexLogarithms.ten

theorem even :
    ¬ PartialUnary.Even (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_even ComplexLogarithms.ten

theorem odd :
    ¬ PartialUnary.Odd (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_odd ComplexLogarithms.ten

theorem additive :
    ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_additive ComplexLogarithms.ten

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_multiplicative ComplexLogarithms.ten

theorem continuous :
    ¬ PartialUnary.Continuous (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_continuous ComplexLogarithms.ten

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_differentiable ComplexLogarithms.ten

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_continuouslyDifferentiable ComplexLogarithms.ten

theorem smooth :
    ¬ PartialUnary.Smooth (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_smooth ComplexLogarithms.ten

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_analytic ComplexLogarithms.ten

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  by
  obtain ⟨c, e, c1, c2⟩ := ComplexLogarithms.ten.real
  obtain ⟨z, i, h, k⟩ := FixedPoints.log c1 c2
  rw [← e] at h k
  exact FixedPoints.conj h i k

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Orbits.logs ComplexLogarithms.ten

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_exponential (ComplexLogarithms.one ComplexLogarithms.ten) (ComplexLogarithms.one ComplexLogarithms.ten) fun h => by
    rw [mul_zero] at h
    have := ComplexLogarithms.injective ComplexLogarithms.ten _ _ _ h (ComplexLogarithms.one ComplexLogarithms.ten); norm_num at this

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_logarithmic (a := -1) (b := -1) ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩ fun h => by
    rw [neg_mul_neg, one_mul] at h
    have := ComplexLogarithms.minus ComplexLogarithms.ten ⟨by norm_num, rfl⟩
    have h := h.2; rw [Complex.log_one, zero_div] at h; exact this (add_self_eq_zero.mp h.symm)

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 0) ⟨one_ne_zero, by rw [Complex.log_one, zero_div]⟩ (b := 10) (y := 1) ⟨by norm_num, div_self (by rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]; exact_mod_cast (Real.log_pos (show (1 : ℝ) < 10 by norm_num)).ne')⟩ (by norm_num [Complex.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  ComplexSlopes.log10

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  FarAway.pole 0 FarAway.not_zero (FarAway.log_up (q := 10) (by norm_num) (by norm_num))

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => ((10 : ℕ) : ℂ) ^ (2 * n)) (fun n => (2 * n : ℕ)) (FarAway.away (FarAway.power_size (q := 10) (by norm_num))) (fun n => FarAway.log_power (q := 10) (by norm_num) (by norm_num) n) fun n => by rw [Complex.norm_natCast]; exact_mod_cast (Nat.le_mul_of_pos_left n two_pos))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 10 = b : ℂ → ℂ → Prop) :=
  FarAway.not_oblique_complex (FarAway.slow_on FarAway.self FarAway.complex_far (fun n => ((10 : ℕ) : ℂ) ^ (2 * n)) (fun n => (2 * n : ℕ)) (FarAway.away (FarAway.power_size (q := 10) (by norm_num))) (fun n => FarAway.log_power (q := 10) (by norm_num) (by norm_num) n) (FarAway.power_far (q := 10) (by norm_num)))

end unary.complex.log10
