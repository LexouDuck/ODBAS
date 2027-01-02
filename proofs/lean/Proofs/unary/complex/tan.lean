import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.ComplexAsymptotes
import Odbas.ComplexOrbits
import Odbas.ComplexSlopes
import Odbas.Domains
import Odbas.FarAway
import Odbas.FixedPoints
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℂ, tan) -/

namespace unary.complex.tan
open Odbas Odbas.Domains

private theorem reach (x : ℝ) : (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) (Real.arctan x : ℝ) x := by
  refine ⟨?_, by rw [← Complex.ofReal_tan, Real.tan_arctan]⟩
  rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr (Real.cos_arctan_pos x).ne'
private theorem zero : (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) 0 0 := ⟨by simp, Complex.tan_zero⟩
private theorem one : (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) (Real.pi / 4 : ℝ) 1 := by
  have := reach 1; rwa [Real.arctan_one, Complex.ofReal_one] at this
private theorem turn : (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) Real.pi 0 := by
  refine ⟨by simp, ?_⟩; rw [← Complex.ofReal_tan, Real.tan_pi, Complex.ofReal_zero]
private theorem no : ¬ Complex.cos (Real.pi / 2 : ℝ) ≠ 0 := by
  rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
private theorem regular : Regular (fun a : ℂ => Complex.cos a ≠ 0) Complex.tan :=
  ⟨fun _ h => Complex.contDiffAt_tan.mpr h⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  ⟨0, zero⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_antiIdentity zero

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_constant one (b := 0) (by simp)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_idempotent (reach (Real.pi / 2)) fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_unipotent zero zero no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_potent (reach (Real.pi / 2)) no

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  fun h => Complex.ofReal_ne_zero.mpr Real.pi_ne_zero (h _ _ _ turn zero)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  fun h => by
  -- if sin(z) = i cos(z), then sin²(z) + cos²(z) = 0
  obtain ⟨z, n, e⟩ := h Complex.I
  rw [Complex.tan, div_eq_iff n] at e
  have := Complex.sin_sq_add_cos_sq z
  rw [e, mul_pow, Complex.I_sq] at this; norm_num at this

theorem even :
    ¬ PartialUnary.Even (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_even one fun h => by
  have := h.2; rw [Complex.tan_neg, one.2] at this; norm_num at this

theorem odd : PartialUnary.Odd (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  fun a x ⟨h, e⟩ => ⟨by rwa [Complex.cos_neg], by rw [Complex.tan_neg, e]⟩

theorem periodic :
    PartialUnary.Periodic (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  ⟨Real.pi, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, fun a x => by
  simp only [Complex.cos_add_pi, Complex.tan_add_pi, neg_ne_zero]⟩

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_additive one one fun h => no (by
  rw [show Real.pi / 2 = Real.pi / 4 + Real.pi / 4 by ring, Complex.ofReal_add]; exact h.1)

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  not_multiplicative turn (b := (1 / 4 : ℝ)) (value (by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne')) fun h => by
  have := h.2
  rw [← Complex.ofReal_mul, show Real.pi * (1 / 4) = Real.pi / 4 by ring, one.2, zero_mul] at this
  exact one_ne_zero this

theorem continuous :
    PartialUnary.Continuous (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  FixedPoints.tan_second.elim fun x ⟨n, h, e⟩ => Twice.two 0 (x : ℂ) zero
    ⟨by exact_mod_cast h, by rw [← Complex.ofReal_tan, e]⟩ (by exact_mod_cast n.symm)

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  Orbits.tan_orbit.elim fun x ⟨h, inj⟩ => Orbits.partial well_defined (fun n => (x n : ℂ))
    (fun n => ⟨by exact_mod_cast (h n).1, by rw [← Complex.ofReal_tan, (h n).2]⟩) fun _ _ e => inj (Complex.ofReal_injective e)

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined zero one one_ne_zero

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  SumsProducts.partial_logarithmic_one (x := (Real.tan 1 : ℝ)) well_defined ⟨by rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast Real.cos_one_pos.ne', by rw [Complex.ofReal_tan, Complex.ofReal_one]⟩
    (by exact_mod_cast (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos (by linarith [Real.pi_gt_three])).ne')

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  Steepness.not_isometry_part (a := Real.pi) (b := 0) (x := 0) (y := 0) ⟨by rw [Complex.cos_pi]; norm_num, by rw [Complex.tan, Complex.sin_pi, zero_div]⟩ ⟨by rw [Complex.cos_zero]; exact one_ne_zero, Complex.tan_zero⟩
  (by rw [dist_self]; exact (dist_pos.mpr (by exact_mod_cast Real.pi_pos.ne')).ne)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  ComplexSlopes.tan

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  FarAway.periodic_complex (p := Real.pi) FarAway.one_pi (fun a x => by simp only [Complex.cos_add_pi, Complex.tan_add_pi, ne_eq, neg_eq_zero])
    (⟨by rw [Complex.cos_zero]; norm_num, Complex.tan_zero⟩)
    (FarAway.quarter) (by norm_num)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  FarAway.periodic_complex_slant (p := Real.pi) FarAway.one_pi (fun a x => by simp only [Complex.cos_add_pi, Complex.tan_add_pi, ne_eq, neg_eq_zero])
    (⟨by rw [Complex.cos_zero]; norm_num, Complex.tan_zero⟩)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Complex.cos a ≠ 0 ∧ Complex.tan a = b : ℂ → ℂ → Prop) :=
  FarAway.pole (Real.pi / 2) FarAway.tan_near FarAway.tan_up

end unary.complex.tan
