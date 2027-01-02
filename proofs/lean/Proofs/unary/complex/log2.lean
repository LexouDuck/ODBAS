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

/-! (ℂ, log₂) -/

namespace unary.complex.log2
open Odbas

theorem well_defined :
    PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  Domains.wellDefined

theorem injective :
    PartialUnary.Injective (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.injective ComplexLogarithms.two

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.hasFixedPoint ComplexLogarithms.two

theorem closed :
    ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  Domains.not_closed ComplexLogarithms.no

theorem closed_except :
    PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) 0 :=
  fun _ h => ⟨_, h, rfl⟩

theorem identity :
    ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  Domains.not_identity ComplexLogarithms.no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  Domains.not_involutive ComplexLogarithms.no

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_antiIdentity ComplexLogarithms.two

theorem constant :
    ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_constant ComplexLogarithms.two

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_idempotent ComplexLogarithms.two

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_unipotent ComplexLogarithms.two

theorem potent :
    ¬ PartialUnary.Potent (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_potent ComplexLogarithms.two

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_surjective ComplexLogarithms.two

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_periodic ComplexLogarithms.two

theorem even :
    ¬ PartialUnary.Even (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_even ComplexLogarithms.two

theorem odd :
    ¬ PartialUnary.Odd (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_odd ComplexLogarithms.two

theorem additive :
    ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_additive ComplexLogarithms.two

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_multiplicative ComplexLogarithms.two

theorem continuous :
    ¬ PartialUnary.Continuous (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_continuous ComplexLogarithms.two

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_differentiable ComplexLogarithms.two

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_continuouslyDifferentiable ComplexLogarithms.two

theorem smooth :
    ¬ PartialUnary.Smooth (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_smooth ComplexLogarithms.two

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexLogarithms.not_analytic ComplexLogarithms.two

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  by
  obtain ⟨c, e, c1, c2⟩ := ComplexLogarithms.two.real
  obtain ⟨z, i, h, k⟩ := FixedPoints.log c1 c2
  rw [← e] at h k
  exact FixedPoints.conj h i k

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  Orbits.logs ComplexLogarithms.two

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_exponential (ComplexLogarithms.one ComplexLogarithms.two) (ComplexLogarithms.one ComplexLogarithms.two) fun h => by
    rw [mul_zero] at h
    have := ComplexLogarithms.injective ComplexLogarithms.two _ _ _ h (ComplexLogarithms.one ComplexLogarithms.two); norm_num at this

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_logarithmic (a := -1) (b := -1) ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩ fun h => by
    rw [neg_mul_neg, one_mul] at h
    have := ComplexLogarithms.minus ComplexLogarithms.two ⟨by norm_num, rfl⟩
    have h := h.2; rw [Complex.log_one, zero_div] at h; exact this (add_self_eq_zero.mp h.symm)

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 0) ⟨one_ne_zero, by rw [Complex.log_one, zero_div]⟩ (b := 4) (y := 2) ⟨by norm_num, by
    have l : Complex.log 2 ≠ 0 := by rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]; exact_mod_cast (Real.log_pos one_lt_two).ne'
    have : Complex.log 4 = 2 * Complex.log 2 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num), show ((OfNat.ofNat 4 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
    rw [this, mul_div_cancel_right₀ _ l]⟩ (by norm_num [Complex.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  ComplexSlopes.log2

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  FarAway.pole 0 FarAway.not_zero (FarAway.log_up (q := 2) (by norm_num) (by norm_num))

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  FarAway.not_horizontal_complex (FarAway.flees_on FarAway.self (fun n => ((2 : ℕ) : ℂ) ^ (2 * n)) (fun n => (2 * n : ℕ)) (FarAway.away (FarAway.power_size (q := 2) (by norm_num))) (fun n => FarAway.log_power (q := 2) (by norm_num) (by norm_num) n) fun n => by rw [Complex.norm_natCast]; exact_mod_cast (Nat.le_mul_of_pos_left n two_pos))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a ≠ 0 ∧ Complex.log a / Complex.log 2 = b : ℂ → ℂ → Prop) :=
  FarAway.not_oblique_complex (FarAway.slow_on FarAway.self FarAway.complex_far (fun n => ((2 : ℕ) : ℂ) ^ (2 * n)) (fun n => (2 * n : ℕ)) (FarAway.away (FarAway.power_size (q := 2) (by norm_num))) (fun n => FarAway.log_power (q := 2) (by norm_num) (by norm_num) n) (FarAway.power_far (q := 2) (by norm_num)))

end unary.complex.log2
