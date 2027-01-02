import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.Domains
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.Hyperbolic
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, tanh) -/

namespace unary.complex.tanh
open Odbas Odbas.Domains

/-- tanh(i x) = i tan(x) -/
private theorem reach (x : ℝ) : (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) (Real.arctan x * Complex.I) (x * Complex.I) := by
  refine ⟨?_, by rw [Complex.tanh_mul_I, ← Complex.ofReal_tan, Real.tan_arctan]⟩
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr (Real.cos_arctan_pos x).ne'
private theorem zero : (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) 0 0 := ⟨by simp, Complex.tanh_zero⟩
private theorem one : (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) ((Real.pi / 4 : ℝ) * Complex.I) Complex.I := by
  have := reach 1; rwa [Real.arctan_one, Complex.ofReal_one, one_mul] at this
private theorem turn : (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) (Real.pi * Complex.I) 0 := by
  refine ⟨by rw [Complex.cosh_mul_I]; simp, ?_⟩
  rw [Complex.tanh_mul_I, ← Complex.ofReal_tan, Real.tan_pi, Complex.ofReal_zero, zero_mul]
private theorem no : ¬ Complex.cosh ((Real.pi / 2 : ℝ) * Complex.I) ≠ 0 := by
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
private theorem regular : Regular (fun a : ℂ => Complex.cosh a ≠ 0) Complex.tanh := by
  refine ⟨fun a h => ?_⟩
  have : Complex.tanh = fun z => Complex.sinh z / Complex.cosh z := funext Complex.tanh_eq_sinh_div_cosh
  rw [this]; exact Complex.contDiff_sinh.contDiffAt.div Complex.contDiff_cosh.contDiffAt h

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  ⟨0, zero⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_antiIdentity zero

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_constant one (b := 0) (by simp [Complex.I_ne_zero.symm])

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_idempotent (reach (Real.pi / 2)) fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_unipotent zero zero no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_potent (reach (Real.pi / 2)) no

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  fun h => absurd (h _ _ _ turn zero) (by simp [Real.pi_ne_zero])

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  fun h => by
  -- if sinh(z) = cosh(z), then cosh²(z) − sinh²(z) = 0
  obtain ⟨z, n, e⟩ := h 1
  rw [Complex.tanh_eq_sinh_div_cosh, div_eq_iff n, one_mul] at e
  have := Complex.cosh_sq_sub_sinh_sq z
  rw [e, sub_self] at this; exact zero_ne_one this

theorem even :
    ¬ PartialUnary.Even (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_even one fun h => by
  have := h.2; rw [Complex.tanh_neg, one.2, neg_eq_self] at this; exact Complex.I_ne_zero this

theorem odd :
    PartialUnary.Odd (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  fun a x ⟨h, e⟩ => ⟨by rwa [Complex.cosh_neg], by rw [Complex.tanh_neg, e]⟩

theorem periodic :
    PartialUnary.Periodic (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  ⟨Real.pi * Complex.I, by simp [Real.pi_ne_zero], fun a x => by
  simp only [Complex.cosh_add_pi_mul_I, Complex.tanh_add_pi_mul_I, neg_ne_zero]⟩

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_additive one one fun h => no (by
  rw [show Real.pi / 2 = Real.pi / 4 + Real.pi / 4 by ring, Complex.ofReal_add, add_mul]; exact h.1)

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  not_multiplicative turn (b := (1 / 4 : ℝ)) (value (by
    rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')) fun h => by
  have := h.2
  rw [show (Real.pi * Complex.I * (1 / 4 : ℝ) : ℂ) = (Real.pi / 4 : ℝ) * Complex.I by push_cast; ring, one.2,
    zero_mul] at this
  exact Complex.I_ne_zero this

theorem continuous :
    PartialUnary.Continuous (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  FixedPoints.tan_second.elim fun x ⟨n, h, e⟩ => Twice.two 0 (x * Complex.I : ℂ) zero
    -- tanh(i x) = i tan(x)
    ⟨by rw [Complex.cosh_mul_I]; exact_mod_cast h, by rw [Complex.tanh_mul_I, ← Complex.ofReal_tan, e]⟩
    (mul_ne_zero (by exact_mod_cast n) Complex.I_ne_zero).symm

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  Orbits.tan_orbit.elim fun x ⟨h, inj⟩ => Orbits.partial well_defined (fun n => (x n * Complex.I : ℂ))
    -- tanh(i x) = i tan(x)
    (fun n => ⟨by rw [Complex.cosh_mul_I]; exact_mod_cast (h n).1, by rw [Complex.tanh_mul_I, ← Complex.ofReal_tan, (h n).2]⟩)
    fun _ _ e => inj (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero e))

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined zero one Complex.I_ne_zero

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_logarithmic_one (x := (Real.tanh 1 : ℝ)) well_defined ⟨by rw [← Complex.ofReal_one, ← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos 1).ne', by rw [Complex.ofReal_tanh, Complex.ofReal_one]⟩
    (by exact_mod_cast Hyperbolic.tanh_pos.ne')

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  Steepness.not_isometry_part (a := Real.pi * Complex.I) (b := 0) (x := 0) (y := 0) ⟨by rw [Complex.cosh_mul_I, Complex.cos_pi]; norm_num, by rw [Complex.tanh, Complex.sinh_mul_I, Complex.sin_pi, zero_mul, zero_div]⟩ ⟨by rw [Complex.cosh_zero]; exact one_ne_zero, Complex.tanh_zero⟩
  (by rw [dist_self]; exact (dist_pos.mpr (mul_ne_zero (by exact_mod_cast Real.pi_pos.ne') Complex.I_ne_zero)).ne)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  ComplexSlopes.tanh

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  FarAway.periodic_complex (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [Complex.tanh_eq_sinh_div_cosh, FarAway.sinh_turn, FarAway.cosh_turn])
    (⟨by rw [Complex.cosh_zero]; norm_num, Complex.tanh_zero⟩)
    (FarAway.tanh_quarter) Complex.I_ne_zero.symm

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  FarAway.periodic_complex_slant (p := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun a x => by simp only [Complex.tanh_eq_sinh_div_cosh, FarAway.sinh_turn, FarAway.cosh_turn])
    (⟨by rw [Complex.cosh_zero]; norm_num, Complex.tanh_zero⟩)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Complex.cosh a ≠ 0 ∧ Complex.tanh a = b : ℂ → ℂ → Prop) :=
  FarAway.pole (Real.pi / 2 * Complex.I) FarAway.tanh_near FarAway.tanh_up

end unary.complex.tanh
