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
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, sec) -/

namespace unary.real.sec
open Odbas Odbas.Domains

private theorem zero : (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) 0 1 := by simp
private theorem turn : (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) Real.pi (-1) := by simp
private theorem whole : (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) (2 * Real.pi) 1 := by simp
private theorem third : (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) (Real.pi / 3) 2 := by
  beta_reduce; rw [Real.cos_pi_div_three]; norm_num
private theorem no : ¬ Real.cos (Real.pi / 2) ≠ 0 := not_not.mpr Real.cos_pi_div_two
private theorem one : (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) 1 (Real.cos 1)⁻¹ := ⟨Real.cos_one_pos.ne', rfl⟩
/-- π/2 is more than 1, so it is the secant of something, but it has none. -/
private theorem reach : (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) (Real.arccos (Real.pi / 2)⁻¹) (Real.pi / 2) := by
  have h : Real.cos (Real.arccos (Real.pi / 2)⁻¹) = (Real.pi / 2)⁻¹ := Real.cos_arccos
    (le_trans (by norm_num) (inv_nonneg.mpr (by positivity)))
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
  beta_reduce; rw [h, inv_inv]; exact ⟨by positivity, rfl⟩
/-- Between 3π/2 and 2π, x × cos(x) = 1 somewhere. -/
private theorem fixed : ∃ x, (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) x x := by
  have c : ContinuousOn (fun x => x * Real.cos x) (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by fun_prop
  have z : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp
  obtain ⟨x, _, h⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) c
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp [z], by simp; linarith [Real.pi_gt_three]⟩)
  have h : x * Real.cos x = 1 := h
  have s : Real.cos x ≠ 0 := fun s => by rw [s] at h; norm_num at h
  exact ⟨x, s, (eq_inv_of_mul_eq_one_left h).symm⟩
private theorem regular : Regular (fun a : ℝ => Real.cos a ≠ 0) (fun a => (Real.cos a)⁻¹) :=
  ⟨fun _ h => Real.contDiff_cos.contDiffAt.inv h⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fixed

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, k⟩ := fixed; exact h x k

theorem constant :
    ¬ PartialUnary.Constant (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_constant zero (b := Real.pi) (by simp; norm_num)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_idempotent reach fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_unipotent zero one no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_potent reach no

theorem injective :
    ¬ PartialUnary.Injective (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h (2 * Real.pi) 0 1 whole zero; linarith [Real.pi_pos]

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, d, h⟩ := h 0; exact inv_ne_zero d h

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_increasing zero turn Real.pi_pos.le (by norm_num)

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing zero turn Real.pi_pos (by norm_num)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_decreasing zero third (by positivity) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing zero third (by positivity) (by norm_num)

theorem even : PartialUnary.Even (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a x h => by beta_reduce; rwa [Real.cos_neg]

theorem odd : ¬ PartialUnary.Odd (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_odd zero (by simp; norm_num)

theorem periodic :
    PartialUnary.Periodic (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨2 * Real.pi, by positivity, fun a x => by simp only [Real.cos_add_two_pi]⟩

theorem additive :
    ¬ PartialUnary.Additive (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_additive zero zero (by simp)

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_multiplicative zero turn (by simp; norm_num)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_subadditive turn turn fun _ => by
  rw [← two_mul]; simp; norm_num

theorem convex :
    ¬ PartialUnary.Convex (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  not_convex zero turn (t := 1 / 2) (by norm_num) fun h => absurd (by rw [show 1 / 2 * (0 : ℝ) + (1 - 1 / 2) * Real.pi = Real.pi / 2 by ring]; exact Real.cos_pi_div_two) h

theorem continuous :
    PartialUnary.Continuous (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth :
    PartialUnary.Smooth (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.smooth

theorem analytic :
    PartialUnary.Analytic (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  by
  obtain ⟨x, n, h⟩ := FixedPoints.sec_second
  have p := Real.pi_gt_three
  -- and the other one is above 0, between 3π/2 and 2π
  have c : ContinuousOn (fun x => x * Real.cos x) (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by fun_prop
  have z : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp
  obtain ⟨y, l, e⟩ := intermediate_value_Icc (by linarith) c
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp [z], by simp; linarith⟩)
  exact Twice.two x y h ⟨right_ne_zero_of_mul_eq_one e, (eq_inv_of_mul_eq_one_left e).symm⟩ (by linarith [l.1])

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Orbits.sec_orbit.elim fun x ⟨h, inj⟩ => Orbits.partial well_defined x h inj

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential third third fun h => by
    have h := h.2
    rw [show Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at h; norm_num at h

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined one (inv_ne_zero Real.cos_one_pos.ne')

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h Real.pi (-1) ⟨by rw [Real.cos_pi]; norm_num, by rw [Real.cos_pi]; norm_num⟩) (not_le.mpr (by linarith [Real.pi_pos]))

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  have o : Real.cos 0 ≠ 0 ∧ (Real.cos 0)⁻¹ = 1 := by rw [Real.cos_zero]; norm_num
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 0 0 1 1 o o
  rw [add_zero, o.2] at k; linarith

theorem bounded :
    ¬ PartialUnary.Bounded (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Bounds.not_bounded_part fun n => by
    have p : (0 : ℝ) < |n| + 1 := by positivity
    have q : (|n| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg n])
    have e : Real.cos (Real.arccos (|n| + 1)⁻¹) = (|n| + 1)⁻¹ := Real.cos_arccos (by have := inv_pos.mpr p; linarith) q
    exact ⟨Real.arccos (|n| + 1)⁻¹, |n| + 1, ⟨by rw [e]; exact inv_ne_zero p.ne', by rw [e, inv_inv]⟩, by linarith [le_abs_self n]⟩

theorem concave :
    ¬ PartialUnary.Concave (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result halfway
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 0 Real.pi (1 / 2) _ _ ⟨by rw [Real.cos_zero]; exact one_ne_zero, rfl⟩ ⟨by rw [Real.cos_pi]; norm_num, rfl⟩ ⟨by norm_num, by norm_num⟩
  exact k (by rw [show 1 / 2 * 0 + (1 - 1 / 2) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two])

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := 2 * Real.pi) (b := 0) (x := 1) (y := 1) ⟨by rw [Real.cos_two_pi]; exact one_ne_zero, by rw [Real.cos_two_pi, inv_one]⟩
  ⟨by rw [Real.cos_zero]; exact one_ne_zero, by rw [Real.cos_zero, inv_one]⟩
  (by rw [dist_self]; exact (dist_pos.mpr fun h => by linarith [Real.pi_pos]).ne)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  Slopes.sec

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [Real.cos_add_two_pi])
    (show Real.cos 0 ≠ 0 ∧ _ = (1 : ℝ) by rw [Real.cos_zero]; norm_num)
    (show Real.cos Real.pi ≠ 0 ∧ _ = (-1 : ℝ) by rw [Real.cos_pi]; norm_num) (by norm_num)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.periodic_real_slant (p := 2 * Real.pi) Real.two_pi_pos (fun a x => by simp only [Real.cos_add_two_pi])
    (show Real.cos 0 ≠ 0 ∧ _ = (1 : ℝ) by rw [Real.cos_zero]; norm_num)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => Real.cos a ≠ 0 ∧ (Real.cos a)⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.left_of (Real.pi / 2) FarAway.far_top FarAway.cos_low Slopes.sec_up

end unary.real.sec
