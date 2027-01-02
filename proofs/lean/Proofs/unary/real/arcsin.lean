import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Domains
import Odbas.FixedPoints
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, arcsin) -/

namespace unary.real.arcsin
open Odbas Odbas.Domains

private theorem zero : (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) 0 0 := ⟨by norm_num, Real.arcsin_zero⟩
private theorem one : (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) 1 (Real.pi / 2) := ⟨by norm_num, Real.arcsin_one⟩
private theorem minus : (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) (-1) (-(Real.pi / 2)) := ⟨by norm_num, Real.arcsin_neg_one⟩
private theorem no : ¬ (-1 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 1) := by norm_num
private theorem far : ¬ (-1 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ 1) := fun h => by linarith [Real.pi_gt_three, h.2]
/-- At 1, the slope is infinite. -/
private theorem steep : ¬ DifferentiableWithinAt ℝ Real.arcsin {a : ℝ | -1 ≤ a ∧ a ≤ 1} 1 := fun h =>
  absurd (h.mono_of_mem_nhdsWithin (t := Set.Iic 1) (by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi 0, isOpen_Ioi, Set.mem_Ioi.mpr one_pos, fun x ⟨p, q⟩ => ⟨by linarith [Set.mem_Ioi.mp p], q⟩⟩))
    (mt Real.differentiableWithinAt_arcsin_Iic.mp (not_not.mpr rfl))

theorem well_defined :
    PartialUnary.WellDefined (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity :
    ¬ PartialUnary.Identity (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  ⟨0, zero⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_antiIdentity zero

theorem constant :
    ¬ PartialUnary.Constant (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_constant zero (b := 1) fun h => by
  have := h.2; rw [Real.arcsin_one] at this; linarith [Real.pi_pos]

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_idempotent one fun h => far h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_unipotent zero zero no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_potent one far

theorem injective :
    PartialUnary.Injective (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun a b x ⟨h, e⟩ ⟨k, i⟩ => Real.injOn_arcsin h k (e.trans i.symm)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, _, h⟩ := h 2; linarith [Real.arcsin_le_pi_div_two x, Real.pi_lt_four]

theorem increasing :
    PartialUnary.Increasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ l => by
  subst e i; exact Real.monotone_arcsin l

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ l => by
  subst e i; exact Real.strictMonoOn_arcsin h k l

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_decreasing zero one zero_le_one (by linarith [Real.pi_pos])

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing zero one zero_lt_one (by linarith [Real.pi_pos])

theorem even :
    ¬ PartialUnary.Even (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_even one fun h => by
  have := h.2; rw [Real.arcsin_neg_one] at this; linarith [Real.pi_pos]

theorem odd : PartialUnary.Odd (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun a x ⟨⟨h, k⟩, e⟩ =>
  ⟨⟨by linarith, by linarith⟩, by rw [Real.arcsin_neg, e]⟩

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_periodic injective zero

theorem additive :
    ¬ PartialUnary.Additive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_additive one one fun h => no (by have h := h.1; norm_num at h)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_subadditive one one fun h => absurd (by norm_num at h) no

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_multiplicative one one fun h => by
  have := h.2; rw [mul_one, Real.arcsin_one] at this; nlinarith [Real.pi_gt_three]

theorem convex :
    ¬ PartialUnary.Convex (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_convex minus zero (t := 1 / 2) (by norm_num) fun _ => by
  have : Real.arcsin (1 / 2 * -1 + (1 - 1 / 2) * 0) = -(Real.pi / 6) := by
    rw [show (1 / 2 * -1 + (1 - 1 / 2) * 0 : ℝ) = -(1 / 2) by norm_num, Real.arcsin_neg,
      ← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [this]; linarith [Real.pi_pos]

theorem continuous :
    PartialUnary.Continuous (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  Domains.continuous Real.continuous_arcsin.continuousOn

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_differentiable (a := 1) (by norm_num) steep

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_continuouslyDifferentiable (a := 1) (by norm_num) steep

theorem smooth :
    ¬ PartialUnary.Smooth (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_smooth (a := 1) (by norm_num) steep

theorem analytic :
    ¬ PartialUnary.Analytic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  not_analytic (a := 1) (by norm_num) steep

theorem has_unique_fixed_point :
    PartialUnary.HasUniqueFixedPoint (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  ⟨0, by simp, fun y ⟨⟨a, b⟩, h⟩ => FixedPoints.sin_eq (by conv_lhs => rw [← h, Real.sin_arcsin a b])⟩

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  Orbits.arcsin_ends

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential (a := 1) (b := 1) ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩ fun h => by have h := h.1; norm_num at h

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined ⟨by norm_num, Real.arcsin_one⟩ (by positivity)

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h (-1) _ ⟨by norm_num, Real.arcsin_neg_one⟩
  linarith [Real.pi_gt_three]

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- 1 + 1 is too much
  obtain ⟨v, ⟨k, _⟩, _⟩ := h 1 1 _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  norm_num at k

theorem bounded :
    PartialUnary.Bounded (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  ⟨-(Real.pi / 2), Real.pi / 2, fun a x ⟨_, e⟩ => e ▸ ⟨Real.neg_pi_div_two_le_arcsin a, Real.arcsin_le_pi_div_two a⟩⟩

theorem concave :
    ¬ PartialUnary.Concave (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 0 1 (1 / 2) 0 (Real.pi / 2) ⟨by norm_num, Real.arcsin_zero⟩ ⟨by norm_num, Real.arcsin_one⟩ ⟨by norm_num, by norm_num⟩
  have e : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [show (1 / 2 * 0 + (1 - 1 / 2) * 1 : ℝ) = 1 / 2 by norm_num, e] at k
  linarith [Real.pi_pos]

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := 1) (b := -1) (x := Real.pi / 2) (y := -(Real.pi / 2)) ⟨by norm_num, Real.arcsin_one⟩ ⟨by norm_num, Real.arcsin_neg_one⟩ (by
    intro h
    have h : |Real.pi / 2 - -(Real.pi / 2)| = 2 := h.trans (by norm_num [Real.dist_eq])
    have := le_abs_self (Real.pi / 2 - -(Real.pi / 2))
    linarith [Real.pi_gt_three])

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  Slopes.arcsin

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  Slopes.arcsin_uniform

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  FarAway.bounded_real_v (Real.pi / 2) fun a x e => by
  rw [← e.2]; exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  FarAway.none_h (-1) 1 fun a x e => e.1

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => (-1 ≤ a ∧ a ≤ 1) ∧ Real.arcsin a = b : ℝ → ℝ → Prop) :=
  FarAway.none_o (-1) 1 fun a x e => e.1

end unary.real.arcsin
