import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Odbas.Bounds
import Odbas.Domains
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, cot) -/

namespace unary.real.cot
open Odbas Odbas.Domains

private theorem right : (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) (Real.pi / 2) 0 := ⟨by simp, by simp⟩
private theorem left : (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) (-(Real.pi / 2)) 0 := ⟨by simp, by simp⟩
private theorem one : (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) (Real.pi / 4) 1 :=
  ⟨by rw [Real.sin_pi_div_four]; positivity, by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; exact div_self (by positivity)⟩
private theorem no : ¬ Real.sin 0 ≠ 0 := not_not.mpr Real.sin_zero
private theorem no' : ¬ Real.sin Real.pi ≠ 0 := not_not.mpr Real.sin_pi
/-- Between 0 and π/2, cos(x) = x × sin(x) somewhere. -/
private theorem fixed : ∃ x, (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) x x := by
  have c : ContinuousOn (fun x => Real.cos x - x * Real.sin x) (Set.Icc 0 (Real.pi / 2)) := by fun_prop
  obtain ⟨x, _, h⟩ := intermediate_value_Icc' (by positivity) c
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simp; positivity, by simp⟩)
  have h : Real.cos x - x * Real.sin x = 0 := h
  have s : Real.sin x ≠ 0 := fun s => by
    have := Real.sin_sq_add_cos_sq x; rw [s] at h this; nlinarith
  exact ⟨x, s, by rw [div_eq_iff s]; linarith⟩
private theorem regular : Regular (fun a : ℝ => Real.sin a ≠ 0) (fun a => Real.cos a / Real.sin a) :=
  ⟨fun _ h => Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt h⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fixed

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, k⟩ := fixed; exact h x k

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_constant right (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_idempotent right fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨x, k⟩ := fixed; exact not_unipotent (D := fun a : ℝ => Real.sin a ≠ 0) (b := 0) k k no h

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_potent right no

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h (Real.pi / 2) (-(Real.pi / 2)) 0 right left; linarith [Real.pi_pos]

theorem surjective :
    PartialUnary.Surjective (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun a => ⟨Real.pi / 2 - Real.arctan a, by
  rw [Real.sin_pi_div_two_sub]; exact (Real.cos_arctan_pos a).ne', by
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]⟩

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_increasing one right (by linarith [Real.pi_pos]) (by norm_num)

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing one right (by linarith [Real.pi_pos]) (by norm_num)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_decreasing left one (by linarith [Real.pi_pos]) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing left one (by linarith [Real.pi_pos]) (by norm_num)

theorem even :
    ¬ PartialUnary.Even (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_even one fun h => by
  have := one.2
  have k : Real.cos (-(Real.pi / 4)) / Real.sin (-(Real.pi / 4)) = 1 := h.2
  rw [Real.sin_neg, Real.cos_neg, div_neg, this] at k; norm_num at k

theorem odd :
    PartialUnary.Odd (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun a x ⟨h, e⟩ =>
  ⟨by rwa [Real.sin_neg, neg_ne_zero], by rw [Real.sin_neg, Real.cos_neg, div_neg, e]⟩

theorem periodic :
    PartialUnary.Periodic (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  ⟨Real.pi, Real.pi_ne_zero, fun a x => by
  simp only [Real.cos_add_pi, Real.sin_add_pi, neg_ne_zero, neg_div_neg_eq]⟩

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_additive right right fun h => no' (by rw [← add_halves Real.pi]; exact h.1)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_subadditive right right fun h => absurd (by rw [← add_halves Real.pi]; exact h) no'

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_multiplicative right (b := 2) (value
    (Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith [Real.pi_gt_three])).ne') fun h =>
  no' (by rw [show Real.pi = Real.pi / 2 * 2 by ring]; exact h.1)

theorem convex :
    ¬ PartialUnary.Convex (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  not_convex right left (t := 1 / 2) (by norm_num) fun h => absurd (by rw [show 1 / 2 * (Real.pi / 2) + (1 - 1 / 2) * -(Real.pi / 2) = 0 by ring]; exact Real.sin_zero) h

theorem continuous :
    PartialUnary.Continuous (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fixed.elim fun x ⟨h, e⟩ => Twice.two x (-x) ⟨h, e⟩
    ⟨by rw [Real.sin_neg]; exact neg_ne_zero.mpr h, by rw [Real.sin_neg, Real.cos_neg, div_neg, e]⟩ fun k =>
      h (by rw [show x = 0 by linarith, Real.sin_zero])

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  Orbits.cot_orbit.elim fun x ⟨h, inj⟩ => Orbits.partial well_defined x h inj

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by
    have h := h.2; rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring] at h; simp at h

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined ⟨(Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne', rfl⟩
    (div_pos Real.cos_one_pos (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three]))).ne'

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h (Real.pi / 2) 0 ⟨by rw [Real.sin_pi_div_two]; norm_num, by rw [Real.cos_pi_div_two, zero_div]⟩) (not_le.mpr (by linarith [Real.pi_pos]))

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result for half a turn
  have s : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
  obtain ⟨v, ⟨k, _⟩, _⟩ := h (Real.pi / 2) (Real.pi / 2) _ _ ⟨s, rfl⟩ ⟨s, rfl⟩
  exact k (by rw [add_halves, Real.sin_pi])

theorem bounded :
    ¬ PartialUnary.Bounded (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  Bounds.of_surjective_part surjective

theorem concave :
    ¬ PartialUnary.Concave (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result halfway
  obtain ⟨v, ⟨k, _⟩, _⟩ := h (Real.pi / 2) (-(Real.pi / 2)) (1 / 2) _ _ ⟨by rw [Real.sin_pi_div_two]; exact one_ne_zero, rfl⟩ ⟨by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num, rfl⟩ ⟨by norm_num, by norm_num⟩
  exact k (by rw [show 1 / 2 * (Real.pi / 2) + (1 - 1 / 2) * -(Real.pi / 2) = 0 by ring, Real.sin_zero])

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := Real.pi / 2) (b := -(Real.pi / 2)) (x := 0) (y := 0) ⟨by rw [Real.sin_pi_div_two]; exact one_ne_zero, by rw [Real.cos_pi_div_two, zero_div]⟩
  ⟨by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num, by rw [Real.cos_neg, Real.cos_pi_div_two, zero_div]⟩
  (by rw [dist_self]; exact (dist_pos.mpr (by linarith [Real.pi_pos] : Real.pi / 2 > -(Real.pi / 2)).ne').ne)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  Slopes.cot

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real (p := Real.pi) Real.pi_pos (fun a x => by simp only [Real.cos_add_pi, Real.sin_add_pi, ne_eq, neg_eq_zero, neg_div_neg_eq])
    (show Real.sin (Real.pi / 2) ≠ 0 ∧ _ = (0 : ℝ) by rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num)
    (show Real.sin (Real.pi / 4) ≠ 0 ∧ _ = (1 : ℝ) by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; exact ⟨by positivity, div_self (by positivity)⟩) (by norm_num)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real_slant (p := Real.pi) Real.pi_pos (fun a x => by simp only [Real.cos_add_pi, Real.sin_add_pi, ne_eq, neg_eq_zero, neg_div_neg_eq])
    (show Real.sin (Real.pi / 2) ≠ 0 ∧ _ = (0 : ℝ) by rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Real.sin a ≠ 0 ∧ Real.cos a / Real.sin a = b : ℝ → ℝ → Prop) :=
  FarAway.right_of 0 FarAway.far_top FarAway.sin_high FarAway.cot_up

end unary.real.cot
