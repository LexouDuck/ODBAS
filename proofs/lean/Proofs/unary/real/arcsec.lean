import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Domains
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, arcsec) -/

namespace unary.real.arcsec
open Odbas Odbas.Domains

private theorem one : (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) 1 0 := ⟨by norm_num, by rw [inv_one, Real.arccos_one]⟩
private theorem minus : (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) (-1) Real.pi := ⟨by norm_num, by rw [inv_neg, inv_one, Real.arccos_neg_one]⟩
private theorem two : (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) 2 (Real.pi / 3) := ⟨by norm_num, by
  rw [← one_div, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]⟩
private theorem after : (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) Real.pi (Real.arccos Real.pi⁻¹) :=
  ⟨by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three], rfl⟩
private theorem inside {a : ℝ} (h : 1 ≤ |a|) : a⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
  have : |a⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h
  exact abs_le.mp this
private theorem no : ¬ 1 ≤ |(0 : ℝ)| := by norm_num
private theorem sum : ¬ 1 ≤ |(1 : ℝ) + -1| := by norm_num
private theorem middle : ¬ 1 ≤ |(1 / 2 : ℝ) * 1 + (1 - 1 / 2) * -1| := by norm_num
private theorem smooth_part : ContinuousOn (fun a : ℝ => Real.arccos a⁻¹) {a : ℝ | 1 ≤ |a|} :=
  Real.continuous_arccos.comp_continuousOn (continuousOn_inv₀.mono fun a (h : 1 ≤ |a|) z => by
    rw [show a = 0 from z] at h; exact no h)
/-- At 1, the slope is infinite. -/
private theorem steep : ¬ DifferentiableWithinAt ℝ (fun a : ℝ => Real.arccos a⁻¹) {a : ℝ | 1 ≤ |a|} 1 := fun h => by
  -- otherwise, so would be that of arccos, which is this function after 1/x
  have m : Set.MapsTo (·⁻¹) (Set.Ioc (0 : ℝ) 1) {a : ℝ | 1 ≤ |a|} := fun x ⟨p, q⟩ => by
    show 1 ≤ |x⁻¹|; rw [abs_of_pos (inv_pos.mpr p)]; exact (one_le_inv₀ p).mpr q
  have i : DifferentiableWithinAt ℝ (·⁻¹) (Set.Ioc (0 : ℝ) 1) 1 :=
    (differentiableAt_inv one_ne_zero).differentiableWithinAt
  have c := DifferentiableWithinAt.comp (1 : ℝ) (by rwa [inv_one]) i m
  have c : DifferentiableWithinAt ℝ Real.arccos (Set.Ioc (0 : ℝ) 1) 1 :=
    c.congr (fun x _ => by simp) (by simp)
  exact absurd (c.mono_of_mem_nhdsWithin (t := Set.Iic 1) (by
    rw [mem_nhdsWithin]; exact ⟨Set.Ioi 0, isOpen_Ioi, Set.mem_Ioi.mpr one_pos, fun x ⟨p, q⟩ => ⟨p, q⟩⟩))
    (mt Real.differentiableWithinAt_arccos_Iic.mp (not_not.mpr rfl))
/-- x × cos(x) never gets to 1 between 1 and π/2: it is less than cos(1) × π/2. -/
private theorem none (x : ℝ) : ¬ (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) x x := fun ⟨h, e⟩ => by
  have c : Real.cos x = x⁻¹ := by
    have := Real.cos_arccos (inside h).1 (inside h).2; rwa [e] at this
  have x0 : 0 ≤ x := e ▸ Real.arccos_nonneg _
  rw [abs_of_nonneg x0] at h
  have p : 0 < x := by linarith
  have q : x < Real.pi / 2 := by
    by_contra q
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp q) (by linarith [e ▸ Real.arccos_le_pi x⁻¹])
    rw [c] at this; linarith [inv_pos.mpr p]
  have r : Real.cos x ≤ Real.cos 1 := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one (by linarith) h
  have : x * Real.cos x = 1 := by rw [c]; exact mul_inv_cancel₀ p.ne'
  nlinarith [Real.cos_one_le, Real.pi_lt_d2, Real.cos_one_pos]

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun ⟨x, h⟩ => none x h

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) := none

theorem constant :
    ¬ PartialUnary.Constant (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_constant one (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_idempotent one fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_unipotent minus after no

theorem potent : ¬ PartialUnary.Potent (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_potent one no

theorem injective :
    PartialUnary.Injective (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a b x ⟨h, e⟩ ⟨k, i⟩ =>
  inv_injective (Real.strictAntiOn_arccos.injOn (inside h) (inside k) (e.trans i.symm))

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, _, h⟩ := h (-1); linarith [Real.arccos_nonneg x⁻¹]

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_increasing minus one (by norm_num) (by linarith [Real.pi_pos])

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing minus one (by norm_num) (by linarith [Real.pi_pos])

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_decreasing one two one_le_two (by linarith [Real.pi_pos])

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing one two one_lt_two (by linarith [Real.pi_pos])

theorem even : ¬ PartialUnary.Even (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_even one fun h => Real.pi_ne_zero (minus.2.symm.trans h.2)

theorem odd : ¬ PartialUnary.Odd (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_odd one fun h => by
  have := minus.2.symm.trans h.2; linarith [Real.pi_pos]

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_periodic injective one

theorem additive :
    ¬ PartialUnary.Additive (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_additive one minus fun h => sum h.1

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_subadditive one minus fun h => absurd h sum

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_multiplicative one minus fun h => by
  have := h.2; rw [one_mul, zero_mul] at this
  exact Real.pi_ne_zero (minus.2.symm.trans this)

theorem convex : ¬ PartialUnary.Convex (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_convex one minus (t := 1 / 2) (by norm_num) fun h => absurd h middle

theorem continuous :
    PartialUnary.Continuous (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  Domains.continuous smooth_part

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_differentiable (a := 1) (by norm_num) steep

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_continuouslyDifferentiable (a := 1) (by norm_num) steep

theorem smooth : ¬ PartialUnary.Smooth (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_smooth (a := 1) (by norm_num) steep

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_analytic (a := 1) (by norm_num) steep

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  Orbits.arcsec_ends

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by
    rw [one_add_one_eq_two, mul_zero] at h; have := well_defined _ _ _ _ rfl h two; linarith [Real.pi_pos]

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic two two fun ⟨_, h⟩ => by
    -- cos(2π/3) is below 0
    have h := congrArg Real.cos h
    rw [show Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
      Real.cos_arccos (by norm_num) (by norm_num)] at h
    norm_num at h

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h 1 0 ⟨by norm_num, by rw [inv_one, Real.arccos_one]⟩
  norm_num at this

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result for 1 − 1
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 1 (-1) _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  norm_num at k

theorem bounded : PartialUnary.Bounded (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨0, Real.pi, fun a x ⟨_, e⟩ => e ▸ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩⟩

theorem concave : ¬ PartialUnary.Concave (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- there is no result for 0
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 1 (-1) (1 / 2) _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩ ⟨by norm_num, by norm_num⟩
  norm_num at k

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := -1) (b := 1) (x := Real.pi) (y := 0) ⟨by norm_num, by rw [inv_neg, inv_one, Real.arccos_neg_one]⟩ ⟨by norm_num, by rw [inv_one, Real.arccos_one]⟩ (by
    intro h
    have h : |Real.pi - 0| = 2 := h.trans (by norm_num [Real.dist_eq])
    have := le_abs_self (Real.pi - 0)
    linarith [Real.pi_gt_three])

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  Slopes.arcsec

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  Slopes.arcsec_uniform

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.bounded_real (Real.pi) fun a x e => by
  rw [← e.2, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.bounded_real_v (Real.pi) fun a x e => by
  rw [← e.2, abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _

theorem horizontally_asymptotic :
    PartialUnary.HorizontallyAsymptotic (fun a b => 1 ≤ |a| ∧ Real.arccos a⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨_, _, Set.mem_insert _ _, FarAway.tends_part ((Filter.eventually_ge_atTop 1).mono fun a h => h.trans (le_abs_self a))
    ((Real.continuous_arccos.tendsto 0).comp tendsto_inv_atTop_zero)⟩

end unary.real.arcsec
