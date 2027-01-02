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

/-! (ℝ, csc) -/

namespace unary.real.csc
open Odbas Odbas.Domains

private theorem top : (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) (Real.pi / 2) 1 := by simp
private theorem bottom : (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) (-(Real.pi / 2)) (-1) := by simp
private theorem sixth : (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) (Real.pi / 6) 2 := by
  beta_reduce; rw [Real.sin_pi_div_six]; norm_num
private theorem later : (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) (Real.pi / 2 + 2 * Real.pi) 1 := by
  beta_reduce; rw [Real.sin_add_two_pi]; simp
private theorem no : ¬ Real.sin 0 ≠ 0 := not_not.mpr Real.sin_zero
private theorem no' : ¬ Real.sin Real.pi ≠ 0 := not_not.mpr Real.sin_pi
/-- π is more than 1, so it is the cosecant of something, but it has none. -/
private theorem reach : (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) (Real.arcsin Real.pi⁻¹) Real.pi := by
  have h : Real.sin (Real.arcsin Real.pi⁻¹) = Real.pi⁻¹ := Real.sin_arcsin
    (le_trans (by norm_num) (inv_nonneg.mpr Real.pi_pos.le))
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
  beta_reduce; rw [h, inv_inv]; exact ⟨inv_ne_zero Real.pi_ne_zero, rfl⟩
/-- Between 0 and π/2, x × sin(x) = 1 somewhere. -/
private theorem fixed : ∃ x, (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) x x := by
  have c : ContinuousOn (fun x => x * Real.sin x) (Set.Icc 0 (Real.pi / 2)) := by fun_prop
  obtain ⟨x, _, h⟩ := intermediate_value_Icc (by positivity) c
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp, by simp; linarith [Real.pi_gt_three]⟩)
  have h : x * Real.sin x = 1 := h
  have s : Real.sin x ≠ 0 := fun s => by rw [s] at h; norm_num at h
  exact ⟨x, s, (eq_inv_of_mul_eq_one_left h).symm⟩
private theorem regular : Regular (fun a : ℝ => Real.sin a ≠ 0) (fun a => (Real.sin a)⁻¹) :=
  ⟨fun _ h => Real.contDiff_sin.contDiffAt.inv h⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fixed

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, k⟩ := fixed; exact h x k

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_constant top (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_idempotent reach fun h => no' h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨x, k⟩ := fixed; exact not_unipotent (D := fun a : ℝ => Real.sin a ≠ 0) (b := 0) k k no h

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_potent reach no'

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h (Real.pi / 2 + 2 * Real.pi) (Real.pi / 2) 1 later top; linarith [Real.pi_pos]

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, d, h⟩ := h 0; exact inv_ne_zero d h

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_increasing sixth top (by linarith [Real.pi_pos]) (by norm_num)

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing sixth top (by linarith [Real.pi_pos]) (by norm_num)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_decreasing bottom top (by linarith [Real.pi_pos]) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing bottom top (by linarith [Real.pi_pos]) (by norm_num)

theorem even :
    ¬ PartialUnary.Even (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_even top (by simp; norm_num)

theorem odd : PartialUnary.Odd (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a x ⟨h, e⟩ =>
  ⟨by rwa [Real.sin_neg, neg_ne_zero], by rw [Real.sin_neg, inv_neg, e]⟩

theorem periodic :
    PartialUnary.Periodic (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨2 * Real.pi, by positivity, fun a x => by simp only [Real.sin_add_two_pi]⟩

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_additive top top fun h => no' (by rw [← add_halves Real.pi]; exact h.1)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_subadditive top top fun h => absurd (by rw [← add_halves Real.pi]; exact h) no'

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_multiplicative top (b := 2) (value
    (Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith [Real.pi_gt_three])).ne') fun h =>
  no' (by rw [show Real.pi = Real.pi / 2 * 2 by ring]; exact h.1)

theorem convex :
    ¬ PartialUnary.Convex (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_convex top bottom (t := 1 / 2) (by norm_num) fun h => absurd (by rw [show 1 / 2 * (Real.pi / 2) + (1 - 1 / 2) * -(Real.pi / 2) = 0 by ring]; exact Real.sin_zero) h

theorem continuous :
    PartialUnary.Continuous (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fixed.elim fun x ⟨h, e⟩ => Twice.two x (-x) ⟨h, e⟩
    ⟨by rw [Real.sin_neg]; exact neg_ne_zero.mpr h, by rw [Real.sin_neg, inv_neg, e]⟩ fun k =>
      h (by rw [show x = 0 by linarith, Real.sin_zero])

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Orbits.csc_orbit.elim fun x ⟨h, inj⟩ => Orbits.partial well_defined x h inj

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential top top fun h => no' (by have := h.1; rwa [add_halves] at this)

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined ⟨(Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne', rfl⟩
    (inv_ne_zero (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne')

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  have s : Real.sin (5 * (Real.pi / 2)) = 1 := by
    rw [show 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_div_two]
  have := h (5 * (Real.pi / 2)) 1 ⟨by rw [s]; exact one_ne_zero, by rw [s, inv_one]⟩
  linarith [Real.pi_gt_three]

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result for half a turn
  have s : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
  obtain ⟨v, ⟨k, _⟩, _⟩ := h (Real.pi / 2) (Real.pi / 2) _ _ ⟨s, rfl⟩ ⟨s, rfl⟩
  exact k (by rw [add_halves, Real.sin_pi])

theorem bounded :
    ¬ PartialUnary.Bounded (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Bounds.not_bounded_part fun n => by
    have p : (0 : ℝ) < |n| + 1 := by positivity
    have q : (|n| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg n])
    have e : Real.sin (Real.arcsin (|n| + 1)⁻¹) = (|n| + 1)⁻¹ := Real.sin_arcsin (by have := inv_pos.mpr p; linarith) q
    exact ⟨Real.arcsin (|n| + 1)⁻¹, |n| + 1, ⟨by rw [e]; exact inv_ne_zero p.ne', by rw [e, inv_inv]⟩, by linarith [le_abs_self n]⟩

theorem concave :
    ¬ PartialUnary.Concave (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result halfway
  obtain ⟨v, ⟨k, _⟩, _⟩ := h (Real.pi / 2) (-(Real.pi / 2)) (1 / 2) _ _ ⟨by rw [Real.sin_pi_div_two]; exact one_ne_zero, rfl⟩ ⟨by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num, rfl⟩ ⟨by norm_num, by norm_num⟩
  exact k (by rw [show 1 / 2 * (Real.pi / 2) + (1 - 1 / 2) * -(Real.pi / 2) = 0 by ring, Real.sin_zero])

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := Real.pi / 2 + 2 * Real.pi) (b := Real.pi / 2) (x := 1) (y := 1) ⟨by rw [Real.sin_add_two_pi, Real.sin_pi_div_two]; exact one_ne_zero, by rw [Real.sin_add_two_pi, Real.sin_pi_div_two, inv_one]⟩
  ⟨by rw [Real.sin_pi_div_two]; exact one_ne_zero, by rw [Real.sin_pi_div_two, inv_one]⟩
  (by rw [dist_self]; exact (dist_pos.mpr fun h => by linarith [Real.pi_pos]).ne)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Slopes.csc

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [Real.sin_add_two_pi])
    (show Real.sin (Real.pi / 2) ≠ 0 ∧ _ = (1 : ℝ) by rw [Real.sin_pi_div_two]; norm_num)
    (show Real.sin (-(Real.pi / 2)) ≠ 0 ∧ _ = (-1 : ℝ) by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num) (by norm_num)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real_slant (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [Real.sin_add_two_pi])
    (show Real.sin (Real.pi / 2) ≠ 0 ∧ _ = (1 : ℝ) by rw [Real.sin_pi_div_two]; norm_num)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Real.sin a ≠ 0 ∧ (Real.sin a)⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.right_of 0 FarAway.far_top FarAway.sin_high Slopes.csc_up

end unary.real.csc
