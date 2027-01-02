import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.Domains
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, tan) -/

namespace unary.real.tan
open Odbas Odbas.Domains

private theorem zero : (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) 0 0 := ⟨by simp, Real.tan_zero⟩
private theorem one : (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) (Real.pi / 4) 1 :=
  ⟨by rw [Real.cos_pi_div_four]; positivity, Real.tan_pi_div_four⟩
private theorem turn : (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) Real.pi 0 := ⟨by simp, Real.tan_pi⟩
private theorem back : (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) (Real.pi - Real.pi / 4) (-1) :=
  ⟨by rw [Real.cos_pi_sub, Real.cos_pi_div_four]; simp, by rw [Real.tan_pi_sub, Real.tan_pi_div_four]⟩
private theorem no : ¬ Real.cos (Real.pi / 2) ≠ 0 := not_not.mpr Real.cos_pi_div_two
private theorem reach (x : ℝ) : (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) (Real.arctan x) x :=
  ⟨(Real.cos_arctan_pos x).ne', Real.tan_arctan x⟩
private theorem regular : Regular (fun a : ℝ => Real.cos a ≠ 0) Real.tan :=
  ⟨fun _ h => Real.contDiffAt_tan.mpr h⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  ⟨0, zero⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_antiIdentity zero

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_constant one (b := 0) (by simp)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_idempotent (reach (Real.pi / 2)) fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_unipotent zero zero no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_potent (reach (Real.pi / 2)) no

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  fun h => Real.pi_ne_zero (h _ _ _ turn zero)

theorem surjective :
    PartialUnary.Surjective (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  fun a => ⟨_, reach a⟩

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_increasing one back (by linarith [Real.pi_pos]) (by norm_num)

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing one back (by linarith [Real.pi_pos]) (by norm_num)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_decreasing zero one (by linarith [Real.pi_pos]) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing zero one (by linarith [Real.pi_pos]) (by norm_num)

theorem even : ¬ PartialUnary.Even (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_even one fun h => by
  have := h.2; rw [Real.tan_neg, Real.tan_pi_div_four] at this; norm_num at this

theorem odd : PartialUnary.Odd (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  fun a x ⟨h, e⟩ => ⟨by rwa [Real.cos_neg], by rw [Real.tan_neg, e]⟩

theorem periodic :
    PartialUnary.Periodic (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  ⟨Real.pi, Real.pi_ne_zero, fun a x => by
  simp only [Real.cos_add_pi, Real.tan_add_pi, neg_ne_zero]⟩

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_additive one one fun h => no (by rw [show Real.pi / 2 = Real.pi / 4 + Real.pi / 4 by ring]; exact h.1)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_subadditive one one fun h =>
  absurd (by rw [show Real.pi / 2 = Real.pi / 4 + Real.pi / 4 by ring]; exact h) no

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_multiplicative turn (b := 1 / 4) (value (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne') fun h => by
  have := h.2
  rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.tan_pi_div_four, zero_mul] at this
  exact one_ne_zero this

theorem convex :
    ¬ PartialUnary.Convex (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  not_convex zero turn (t := 1 / 2) (by norm_num) fun h => absurd (by rw [show 1 / 2 * (0 : ℝ) + (1 - 1 / 2) * Real.pi = Real.pi / 2 by ring]; exact Real.cos_pi_div_two) h

theorem continuous :
    PartialUnary.Continuous (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth : PartialUnary.Smooth (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  FixedPoints.tan_second.elim fun x ⟨n, h⟩ => Twice.two 0 x zero h n.symm

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  Orbits.tan_orbit.elim fun x ⟨h, inj⟩ => Orbits.partial well_defined x h inj

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined zero one one_ne_zero

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined ⟨Real.cos_one_pos.ne', rfl⟩ (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos (by linarith [Real.pi_gt_three])).ne'

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h Real.pi 0 ⟨by rw [Real.cos_pi]; norm_num, Real.tan_pi⟩) (not_le.mpr Real.pi_pos)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result for a quarter of a turn
  obtain ⟨v, ⟨k, _⟩, _⟩ := h (Real.pi / 4) (Real.pi / 4) _ _ ⟨by rw [Real.cos_pi_div_four]; positivity, rfl⟩ ⟨by rw [Real.cos_pi_div_four]; positivity, rfl⟩
  exact k (by rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two])

theorem bounded : ¬ PartialUnary.Bounded (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  Bounds.of_surjective_part surjective

theorem concave : ¬ PartialUnary.Concave (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result halfway
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 0 Real.pi (1 / 2) _ _ ⟨by rw [Real.cos_zero]; exact one_ne_zero, rfl⟩ ⟨by rw [Real.cos_pi]; norm_num, rfl⟩ ⟨by norm_num, by norm_num⟩
  exact k (by rw [show 1 / 2 * 0 + (1 - 1 / 2) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two])

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := Real.pi) (b := 0) (x := 0) (y := 0) ⟨by rw [Real.cos_pi]; norm_num, Real.tan_pi⟩ ⟨by rw [Real.cos_zero]; exact one_ne_zero, Real.tan_zero⟩
  (by rw [dist_self]; exact (dist_pos.mpr Real.pi_pos.ne').ne)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  Slopes.tan

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real (p := Real.pi) Real.pi_pos (fun a x => by simp only [Real.cos_add_pi, Real.tan_add_pi, ne_eq, neg_eq_zero])
    (⟨by rw [Real.cos_zero]; norm_num, Real.tan_zero⟩)
    (⟨by rw [Real.cos_pi_div_four]; positivity, Real.tan_pi_div_four⟩) (by norm_num)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real_slant (p := Real.pi) Real.pi_pos (fun a x => by simp only [Real.cos_add_pi, Real.tan_add_pi, ne_eq, neg_eq_zero])
    (⟨by rw [Real.cos_zero]; norm_num, Real.tan_zero⟩)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Real.cos a ≠ 0 ∧ Real.tan a = b : ℝ → ℝ → Prop) :=
  FarAway.left_of (Real.pi / 2) FarAway.far_top FarAway.cos_low Real.tendsto_tan_pi_div_two

end unary.real.tan
