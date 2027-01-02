import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.Domains
import Odbas.RealAsymptotes
import Odbas.RealExponentials
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, log₁₀) -/

namespace unary.real.log10
open Odbas

private theorem e : Exponential (fun x a : ℝ => 0 < a ∧ Real.logb 10 a = x) 10 := Exponential.real_log (by norm_num)
private theorem regular : Domains.Regular (fun a : ℝ => 0 < a) (Real.logb 10) :=
  ⟨fun _ h => (Real.contDiffAt_log.mpr h.ne').div_const _⟩

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.wellDefined e

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.antiIdentity e

theorem injective :
    PartialUnary.Injective (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.injective e

theorem increasing :
    PartialUnary.Increasing (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.increasing e

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.strictlyIncreasing e

theorem identity :
    ¬ PartialUnary.Identity (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_identity e

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_hasFixedPoint e

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_involutive e

theorem constant :
    ¬ PartialUnary.Constant (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_constant e

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_idempotent e

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_unipotent e

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_potent e

theorem surjective :
    PartialUnary.Surjective (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  fun x => ⟨_, (Exponential.logb_iff (by norm_num) _ x).mpr rfl⟩

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_decreasing e

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_strictlyDecreasing e

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_periodic e

theorem additive :
    ¬ PartialUnary.Additive (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_additive e

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_multiplicative e

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_subadditive e

theorem even : ¬ PartialUnary.Even (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_even e

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_odd e

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_closed e

theorem convex : ¬ PartialUnary.Convex (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Exponential.Log.not_convex e

theorem continuous :
    PartialUnary.Continuous (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable :
    PartialUnary.Differentiable (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth : PartialUnary.Smooth (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  regular.smooth

theorem analytic : PartialUnary.Analytic (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Orbits.log_ends well_defined Orbits.log_ten_range.1 Orbits.log_ten_range.2 fun _ _ h =>
    ⟨h.1, by rw [← h.2, Real.logb, div_mul_cancel₀ _ (by linarith [Orbits.log_ten_range.1])]⟩

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential (a := 1) (b := 1) (x := 0) (y := 0) ⟨one_pos, Real.logb_one⟩ ⟨one_pos, Real.logb_one⟩ fun h => by
    have : 0 < Real.logb 10 (1 + 1) := Real.logb_pos (by norm_num) (by norm_num)
    rw [h.2, mul_zero] at this; exact this.false

theorem logarithmic :
    PartialUnary.Logarithmic (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨p, h⟩ ⟨q, k⟩ => ⟨mul_pos p q, by rw [Real.logb_mul p.ne' q.ne', h, k]⟩

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h 1 0 ⟨one_pos, Real.logb_one⟩) (by norm_num)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- 3 × 3 is more than 3 + 3
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 3 3 _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  rw [← k] at l
  have a : Real.log (3 + 3) < Real.log (3 * 3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at a
  have p : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, ← add_div, div_le_div_iff_of_pos_right p] at l
  linarith

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Bounds.of_surjective_part surjective

theorem concave : PartialUnary.Concave (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  fun a b t x y ⟨ha, hx⟩ ⟨hb, hy⟩ ⟨t0, t1⟩ => by
  have := strictConcaveOn_log_Ioi.concaveOn.2 ha hb t0 (sub_nonneg.mpr t1) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at this
  refine ⟨_, ⟨convex_Ioi (0 : ℝ) ha hb t0 (sub_nonneg.mpr t1) (add_sub_cancel t 1), rfl⟩, ?_⟩
  have p : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [← hx, ← hy, Real.logb, Real.logb, Real.logb, mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right p]
  exact this

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 0) ⟨one_pos, Real.logb_one⟩ (b := 10) (y := 1) ⟨by norm_num, Real.logb_self_eq_one (by norm_num)⟩ (by norm_num [Real.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  Slopes.log (by norm_num)

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => ((10 : ℕ) : ℝ) ^ (2 * n : ℝ)) (fun n => 2 * n) (FarAway.rpow_up (by norm_num)) (fun n => ⟨by positivity, Real.logb_rpow (by norm_num) (by norm_num)⟩) FarAway.twice)
    (FarAway.below 0 fun a x e => e.1.le)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  FarAway.not_oblique_real
    (FarAway.slow_up (fun n => ((10 : ℕ) : ℝ) ^ (2 * n : ℝ)) (fun n => 2 * n) (FarAway.rpow_up (by norm_num)) (fun n => ⟨by positivity, Real.logb_rpow (by norm_num) (by norm_num)⟩) fun n => by
      rw [abs_of_nonneg (by positivity)]; exact FarAway.rpow_big (by norm_num) n)
    (FarAway.below_slant 0 fun a x e => e.1.le)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => 0 < a ∧ Real.logb 10 a = b : ℝ → ℝ → Prop) :=
  FarAway.right_of 0 FarAway.far_bot FarAway.after (Real.tendsto_logb_nhdsGT_zero (by norm_num))

end unary.real.log10
