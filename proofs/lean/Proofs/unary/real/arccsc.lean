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
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, arccsc) -/

namespace unary.real.arccsc
open Odbas Odbas.Domains

private theorem one : (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) 1 (Real.pi / 2) := ⟨by norm_num, by rw [inv_one, Real.arcsin_one]⟩
private theorem minus : (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) (-1) (-(Real.pi / 2)) :=
  ⟨by norm_num, by rw [inv_neg, inv_one, Real.arcsin_neg_one]⟩
private theorem two : (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) 2 (Real.pi / 6) := ⟨by norm_num, by
  rw [← one_div, ← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]⟩
private theorem after : (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) (Real.pi / 2) (Real.arcsin (Real.pi / 2)⁻¹) :=
  ⟨by rw [abs_of_pos (by positivity)]; linarith [Real.pi_gt_three], rfl⟩
private theorem near : ¬ 1 ≤ |Real.pi / 6| := by
  rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_four]
private theorem inside {a : ℝ} (h : 1 ≤ |a|) : a⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
  have : |a⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h
  exact abs_le.mp this
private theorem no : ¬ 1 ≤ |(0 : ℝ)| := by norm_num
private theorem sum : ¬ 1 ≤ |(1 : ℝ) + -1| := by norm_num
private theorem middle : ¬ 1 ≤ |(1 / 2 : ℝ) * 1 + (1 - 1 / 2) * -1| := by norm_num
private theorem smooth_part : ContinuousOn (fun a : ℝ => Real.arcsin a⁻¹) {a : ℝ | 1 ≤ |a|} :=
  Real.continuous_arcsin.comp_continuousOn (continuousOn_inv₀.mono fun a (h : 1 ≤ |a|) z => by
    rw [show a = 0 from z] at h; exact no h)
/-- At 1, the slope is infinite. -/
private theorem steep : ¬ DifferentiableWithinAt ℝ (fun a : ℝ => Real.arcsin a⁻¹) {a : ℝ | 1 ≤ |a|} 1 := fun h => by
  -- otherwise, so would be that of arcsin, which is this function after 1/x
  have m : Set.MapsTo (·⁻¹) (Set.Ioc (0 : ℝ) 1) {a : ℝ | 1 ≤ |a|} := fun x ⟨p, q⟩ => by
    show 1 ≤ |x⁻¹|; rw [abs_of_pos (inv_pos.mpr p)]; exact (one_le_inv₀ p).mpr q
  have i : DifferentiableWithinAt ℝ (·⁻¹) (Set.Ioc (0 : ℝ) 1) 1 :=
    (differentiableAt_inv one_ne_zero).differentiableWithinAt
  have c := DifferentiableWithinAt.comp (1 : ℝ) (by rwa [inv_one]) i m
  have c : DifferentiableWithinAt ℝ Real.arcsin (Set.Ioc (0 : ℝ) 1) 1 :=
    c.congr (fun x _ => by simp) (by simp)
  exact absurd (c.mono_of_mem_nhdsWithin (t := Set.Iic 1) (by
    rw [mem_nhdsWithin]; exact ⟨Set.Ioi 0, isOpen_Ioi, Set.mem_Ioi.mpr one_pos, fun x ⟨p, q⟩ => ⟨p, q⟩⟩))
    (mt Real.differentiableWithinAt_arcsin_Iic.mp (not_not.mpr rfl))
/-- Between 1 and π/2, x × sin(x) = 1 somewhere. -/
private theorem fixed : ∃ x, (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) x x := by
  have c : ContinuousOn (fun x => x * Real.sin x) (Set.Icc 1 (Real.pi / 2)) := by fun_prop
  obtain ⟨x, ⟨x1, x2⟩, h⟩ := intermediate_value_Icc (by linarith [Real.pi_gt_three]) c
    (show (1 : ℝ) ∈ Set.Icc _ _ from
      ⟨by simp [Real.sin_le_one], by simp; linarith [Real.pi_gt_three]⟩)
  have h : x * Real.sin x = 1 := h
  refine ⟨x, by rwa [abs_of_pos (by linarith)], ?_⟩
  rw [← eq_inv_of_mul_eq_one_right h]
  exact Real.arcsin_sin (by linarith) x2

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) := fixed

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, k⟩ := fixed; exact h x k

theorem constant :
    ¬ PartialUnary.Constant (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_constant one (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_idempotent two fun h => near h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_unipotent one after no

theorem potent : ¬ PartialUnary.Potent (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_potent two near

theorem injective :
    PartialUnary.Injective (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a b x ⟨h, e⟩ ⟨k, i⟩ =>
  inv_injective (Real.injOn_arcsin (inside h) (inside k) (e.trans i.symm))

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨x, d, h⟩ := h 0
  rw [Real.arcsin_eq_zero_iff, inv_eq_zero] at h; subst h; exact no d

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_increasing one two one_le_two (by linarith [Real.pi_pos])

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing one two one_lt_two (by linarith [Real.pi_pos])

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_decreasing minus one (by norm_num) (by linarith [Real.pi_pos])

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing minus one (by norm_num) (by linarith [Real.pi_pos])

theorem even : ¬ PartialUnary.Even (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_even one fun h => by
  have := minus.2.symm.trans h.2; linarith [Real.pi_pos]

theorem odd : PartialUnary.Odd (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a x ⟨h, e⟩ => ⟨by rwa [abs_neg], by rw [inv_neg, Real.arcsin_neg, e]⟩

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_periodic injective one

theorem additive :
    ¬ PartialUnary.Additive (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_additive one minus fun h => sum h.1

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_subadditive one minus fun h => absurd h sum

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_multiplicative one one fun h => by
  have : Real.arcsin (1 * 1)⁻¹ = Real.pi / 2 * (Real.pi / 2) := h.2
  rw [one_mul, inv_one, Real.arcsin_one] at this; nlinarith [Real.pi_gt_three]

theorem convex : ¬ PartialUnary.Convex (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_convex one minus (t := 1 / 2) (by norm_num) fun h => absurd h middle

theorem continuous :
    PartialUnary.Continuous (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  Domains.continuous smooth_part

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_differentiable (a := 1) (by norm_num) steep

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_continuouslyDifferentiable (a := 1) (by norm_num) steep

theorem smooth : ¬ PartialUnary.Smooth (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_smooth (a := 1) (by norm_num) steep

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_analytic (a := 1) (by norm_num) steep

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fixed.elim fun x ⟨h, e⟩ => Twice.two x (-x) ⟨h, e⟩
    ⟨by rwa [abs_neg], by rw [inv_neg, Real.arcsin_neg, e]⟩ fun k => by
      rw [show x = 0 by linarith, abs_zero] at h; norm_num at h

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  Orbits.arccsc_ends

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by
    rw [one_add_one_eq_two] at h; have := well_defined _ _ _ _ rfl h two; nlinarith [Real.pi_gt_three]

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined one (by positivity)

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h (-1) (-(Real.pi / 2)) ⟨by norm_num, by rw [inv_neg, inv_one, Real.arcsin_neg_one]⟩
  linarith [Real.pi_gt_three]

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result for 1 − 1
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 1 (-1) _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  norm_num at k

theorem bounded : PartialUnary.Bounded (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨-(Real.pi / 2), Real.pi / 2, fun a x ⟨_, e⟩ => e ▸ ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩⟩

theorem concave : ¬ PartialUnary.Concave (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result for 0
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 1 (-1) (1 / 2) _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩ ⟨by norm_num, by norm_num⟩
  norm_num at k

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := 1) (b := -1) (x := Real.pi / 2) (y := -(Real.pi / 2)) ⟨by norm_num, by rw [inv_one, Real.arcsin_one]⟩ ⟨by norm_num, by rw [inv_neg, inv_one, Real.arcsin_neg_one]⟩ (by
    intro h
    have h : |Real.pi / 2 - -(Real.pi / 2)| = 2 := h.trans (by norm_num [Real.dist_eq])
    have := le_abs_self (Real.pi / 2 - -(Real.pi / 2))
    linarith [Real.pi_gt_three])

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  Slopes.arccsc

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  Slopes.arccsc_uniform

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.bounded_real (Real.pi / 2) fun a x e => by
  rw [← e.2]; exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.bounded_real_v (Real.pi / 2) fun a x e => by
  rw [← e.2]; exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

theorem horizontally_asymptotic :
    PartialUnary.HorizontallyAsymptotic (fun a b => 1 ≤ |a| ∧ Real.arcsin a⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨_, _, Set.mem_insert _ _, FarAway.tends_part ((Filter.eventually_ge_atTop 1).mono fun a h => h.trans (le_abs_self a))
    ((Real.continuous_arcsin.tendsto 0).comp tendsto_inv_atTop_zero)⟩

end unary.real.arccsc
