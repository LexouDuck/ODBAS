import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Odbas.Domains
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, arccos) -/

namespace unary.real.arccos
open Odbas Odbas.Domains

private theorem one : (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) 1 0 := ⟨by norm_num, Real.arccos_one⟩
private theorem zero : (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) 0 (Real.pi / 2) := ⟨by norm_num, Real.arccos_zero⟩
private theorem minus : (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) (-1) Real.pi := ⟨by norm_num, Real.arccos_neg_one⟩
private theorem no : ¬ (-1 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 1) := by norm_num
private theorem far : ¬ (-1 ≤ Real.pi ∧ Real.pi ≤ 1) := fun h => by linarith [Real.pi_gt_three, h.2]
/-- Between 0 and 1, cos(x) = x somewhere. -/
private theorem fixed : ∃ x, (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) x x := by
  have c : ContinuousOn (fun x => Real.cos x - x) (Set.Icc 0 1) := by fun_prop
  obtain ⟨x, ⟨x0, x1⟩, h⟩ := intermediate_value_Icc' zero_le_one c
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith [Real.cos_le_one 1], by simp⟩)
  have h : Real.cos x - x = 0 := h
  refine ⟨x, ⟨by linarith, x1⟩, ?_⟩
  have e : Real.arccos (Real.cos x) = x := Real.arccos_cos x0 (by linarith [Real.pi_gt_three])
  rwa [show Real.cos x = x by linarith] at e
/-- At 1, the slope is infinite. -/
private theorem steep : ¬ DifferentiableWithinAt ℝ Real.arccos {a : ℝ | -1 ≤ a ∧ a ≤ 1} 1 := fun h =>
  absurd (h.mono_of_mem_nhdsWithin (t := Set.Iic 1) (by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi 0, isOpen_Ioi, Set.mem_Ioi.mpr one_pos, fun x ⟨p, q⟩ => ⟨by linarith [Set.mem_Ioi.mp p], q⟩⟩))
    (mt Real.differentiableWithinAt_arccos_Iic.mp (not_not.mpr rfl))

theorem well_defined :
    PartialUnary.WellDefined (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fixed

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, k⟩ := fixed; exact h x k

theorem constant :
    ¬ PartialUnary.Constant (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_constant one (b := -1) fun h => by
  have := h.2; rw [Real.arccos_neg_one] at this; exact Real.pi_ne_zero this

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_idempotent minus fun h => far h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_unipotent one zero no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_potent minus far

theorem injective :
    PartialUnary.Injective (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun a b x ⟨h, e⟩ ⟨k, i⟩ => Real.strictAntiOn_arccos.injOn h k (e.trans i.symm)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, _, h⟩ := h (-1); linarith [Real.arccos_nonneg x]

theorem decreasing :
    PartialUnary.Decreasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ l => by
  subst e i; exact Real.antitone_arccos l

theorem strictly_decreasing :
    PartialUnary.StrictlyDecreasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ l => by
  subst e i; exact Real.strictAntiOn_arccos h k l

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_increasing zero one zero_le_one (by linarith [Real.pi_pos])

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing zero one zero_lt_one (by linarith [Real.pi_pos])

theorem even :
    ¬ PartialUnary.Even (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_even one fun h => by
  have := h.2; rw [Real.arccos_neg_one] at this; exact Real.pi_ne_zero this

theorem odd :
    ¬ PartialUnary.Odd (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_odd one fun h => by
  have := h.2; rw [Real.arccos_neg_one] at this; linarith [Real.pi_pos]

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_periodic injective one

theorem additive :
    ¬ PartialUnary.Additive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_additive one one fun h => no (by have h := h.1; norm_num at h)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_subadditive one one fun h => absurd (by norm_num at h) no

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_multiplicative zero zero fun h => by
  have := h.2; rw [mul_zero, Real.arccos_zero] at this; nlinarith [Real.pi_gt_three]

theorem convex :
    ¬ PartialUnary.Convex (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_convex zero one (t := 1 / 2) (by norm_num) fun _ => by
  have : Real.arccos (1 / 2 * 0 + (1 - 1 / 2) * 1) = Real.pi / 3 := by
    rw [show (1 / 2 * 0 + (1 - 1 / 2) * 1 : ℝ) = 1 / 2 by norm_num, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [this]; linarith [Real.pi_pos]

theorem continuous :
    PartialUnary.Continuous (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  Domains.continuous Real.continuous_arccos.continuousOn

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_differentiable (a := 1) (by norm_num) steep

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_continuouslyDifferentiable (a := 1) (by norm_num) steep

theorem smooth :
    ¬ PartialUnary.Smooth (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_smooth (a := 1) (by norm_num) steep

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  not_analytic (a := 1) (by norm_num) steep

theorem has_unique_fixed_point :
    PartialUnary.HasUniqueFixedPoint (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  FixedPoints.once Real.strictAntiOn_arccos (fun _ h => ⟨h.1, h.2⟩) fixed

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  Orbits.arccos_ends

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by have h := h.1; norm_num at h

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic zero zero fun h => by
    rw [mul_zero] at h; have := well_defined _ _ _ _ rfl h zero; linarith [Real.pi_pos]

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h 1 _ ⟨by norm_num, Real.arccos_one⟩
  norm_num at this

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- 1 + 1 is too much
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 1 1 _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  norm_num at k

theorem bounded :
    PartialUnary.Bounded (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  ⟨0, Real.pi, fun a x ⟨_, e⟩ => e ▸ ⟨Real.arccos_nonneg a, Real.arccos_le_pi a⟩⟩

theorem concave :
    ¬ PartialUnary.Concave (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨v, ⟨_, k⟩, l⟩ := h (-1) 0 (1 / 2) Real.pi (Real.pi / 2) ⟨by norm_num, Real.arccos_neg_one⟩ ⟨by norm_num, Real.arccos_zero⟩ ⟨by norm_num, by norm_num⟩
  have e : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [show (1 / 2 * -1 + (1 - 1 / 2) * 0 : ℝ) = -(1 / 2) by norm_num, Real.arccos, Real.arcsin_neg, e] at k
  linarith [Real.pi_pos]

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := -1) (b := 1) (x := Real.pi) (y := 0) ⟨by norm_num, Real.arccos_neg_one⟩ ⟨by norm_num, Real.arccos_one⟩ (by
    intro h
    have h : |Real.pi - 0| = 2 := h.trans (by norm_num [Real.dist_eq])
    have := le_abs_self (Real.pi - 0)
    linarith [Real.pi_gt_three])

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  Slopes.arccos

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  Slopes.arccos_uniform

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  FarAway.bounded_real_v (Real.pi) fun a x e => by
  rw [← e.2, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  FarAway.none_h (-1) 1 fun a x e => e.1

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arccos a = b : ℝ → ℝ → Prop) :=
  FarAway.none_o (-1) 1 fun a x e => e.1

end unary.real.arccos
