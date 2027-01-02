import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.Domains
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, ln) -/

namespace unary.real.ln
open Odbas Odbas.Domains

private theorem one : (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) 1 0 := ⟨one_pos, Real.log_one⟩
private theorem e : (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) (Real.exp 1) 1 := ⟨Real.exp_pos 1, Real.log_exp 1⟩
private theorem ee : (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) (Real.exp 2) 2 := ⟨Real.exp_pos 2, Real.log_exp 2⟩
private theorem no : ¬ (0 : ℝ) < 0 := lt_irrefl 0
private theorem lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
private theorem regular : Regular (fun a : ℝ => 0 < a) Real.log :=
  ⟨fun _ h => Real.contDiffAt_log.mpr h.ne'⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) := wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity : ¬ PartialUnary.Identity (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun ⟨x, h, e⟩ => by linarith [Real.log_le_sub_one_of_pos h]

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun a ⟨h, e⟩ => by linarith [Real.log_le_sub_one_of_pos h]

theorem constant : ¬ PartialUnary.Constant (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_constant e (b := 1) (by simp)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_idempotent one fun h => no h.1

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_unipotent e one no

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_potent one no

theorem injective : PartialUnary.Injective (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun a b x ⟨h, e⟩ ⟨k, i⟩ => Real.log_injOn_pos h k (e.trans i.symm)

theorem surjective : PartialUnary.Surjective (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun a => ⟨Real.exp a, Real.exp_pos a, Real.log_exp a⟩

theorem increasing : PartialUnary.Increasing (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨_, i⟩ l => by
  subst e i; exact Real.log_le_log h l

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨_, i⟩ l => by
  subst e i; exact Real.log_lt_log h l

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_decreasing one e lt.le (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing one e lt (by norm_num)

theorem even : ¬ PartialUnary.Even (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_even one (by norm_num)

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_odd one (by norm_num)

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_periodic injective one

theorem additive : ¬ PartialUnary.Additive (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_additive one one fun h => by
  have := h.2; norm_num at this

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_multiplicative e one (by simp)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  not_subadditive one one fun _ => by
  have := Real.log_pos one_lt_two; norm_num; exact this

theorem convex : ¬ PartialUnary.Convex (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- on the way from 1 to e², e is reached before the middle
  have p := Real.exp_pos 1
  have q : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have t1 : Real.exp 1 / (Real.exp 1 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 (Real.exp 2) (Real.exp 1 / (Real.exp 1 + 1)) 0 2 one ee
    ⟨by positivity, t1⟩
  have m : Real.exp 1 / (Real.exp 1 + 1) * 1 + (1 - Real.exp 1 / (Real.exp 1 + 1)) * Real.exp 2 =
      Real.exp 1 := by rw [q]; field_simp; ring
  rw [m, Real.log_exp] at k
  have : (1 - Real.exp 1 / (Real.exp 1 + 1)) * 2 < 1 := by
    rw [show (1 - Real.exp 1 / (Real.exp 1 + 1)) * 2 = 2 / (Real.exp 1 + 1) by field_simp; ring,
      div_lt_one (by positivity)]
    linarith [lt]
  linarith

theorem continuous : PartialUnary.Continuous (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth : PartialUnary.Smooth (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  regular.smooth

theorem analytic : PartialUnary.Analytic (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  Orbits.log_ends (L := 1) well_defined (by norm_num) (by norm_num) fun _ _ h => ⟨h.1, by rw [h.2, mul_one]⟩

theorem exponential : ¬ PartialUnary.Exponential (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential (a := 1) (b := 1) (x := 0) (y := 0) ⟨one_pos, Real.log_one⟩ ⟨one_pos, Real.log_one⟩ fun h => by
    have : 0 < Real.log (1 + 1) := Real.log_pos (by norm_num)
    rw [h.2, mul_zero] at this; exact this.false

theorem logarithmic : PartialUnary.Logarithmic (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨p, h⟩ ⟨q, k⟩ => ⟨mul_pos p q, by rw [Real.log_mul p.ne' q.ne', h, k]⟩

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h 1 0 ⟨one_pos, Real.log_one⟩) (by norm_num)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- 3 × 3 is more than 3 + 3
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 3 3 _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  rw [← k] at l
  have a : Real.log (3 + 3) < Real.log (3 * 3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at a
  linarith

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  Bounds.of_surjective_part surjective

theorem concave : PartialUnary.Concave (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun a b t x y ⟨ha, hx⟩ ⟨hb, hy⟩ ⟨t0, t1⟩ => by
  have := strictConcaveOn_log_Ioi.concaveOn.2 ha hb t0 (sub_nonneg.mpr t1) (add_sub_cancel t 1)
  simp only [smul_eq_mul, hx, hy] at this
  exact ⟨_, ⟨convex_Ioi (0 : ℝ) ha hb t0 (sub_nonneg.mpr t1) (add_sub_cancel t 1), rfl⟩, this⟩

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := Real.exp 2) (x := 2) ⟨Real.exp_pos 2, Real.log_exp 2⟩ (b := 1) (y := 0) ⟨one_pos, Real.log_one⟩ (by
    have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (show 0 < Real.exp 2 - 1 by linarith)]; norm_num; intro; linarith)

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  Slopes.ln

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => Real.exp (2 * n)) (fun n => 2 * n) FarAway.exp_up (fun n => ⟨Real.exp_pos _, Real.log_exp _⟩) FarAway.twice)
    (FarAway.below 0 fun a x e => e.1.le)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  FarAway.not_oblique_real
    (FarAway.slow_up (fun n => Real.exp (2 * n)) (fun n => 2 * n) FarAway.exp_up (fun n => ⟨Real.exp_pos _, Real.log_exp _⟩) fun n => by
      rw [abs_of_nonneg (by positivity)]; exact FarAway.exp_big n)
    (FarAway.below_slant 0 fun a x e => e.1.le)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => 0 < a ∧ Real.log a = b : ℝ → ℝ → Prop) :=
  FarAway.right_of 0 FarAway.far_bot FarAway.after Real.tendsto_log_nhdsGT_zero

end unary.real.ln
