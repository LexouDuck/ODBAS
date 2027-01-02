import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.Domains
import Odbas.NearMisses
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, ²√…) -/

namespace unary.real.sqrt
open Odbas Odbas.Domains

private theorem zero : (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 0 0 := ⟨le_rfl, Real.sqrt_zero⟩
private theorem one : (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 1 1 := ⟨zero_le_one, Real.sqrt_one⟩
private theorem four : (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 4 2 := ⟨by norm_num, by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)⟩
private theorem sixteen : (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 16 4 := ⟨by norm_num, by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)⟩
private theorem two : √2 ≠ 2 := fun h => by
  have := Real.sq_sqrt (zero_le_two (α := ℝ)); rw [h] at this; norm_num at this
private theorem no : ¬ (0 : ℝ) ≤ -1 := by norm_num
/-- The square of √ would have a slope of 2 × √0 × √'(0) = 0 at 0, but it is that of x. -/
private theorem steep : ¬ DifferentiableWithinAt ℝ (fun a => √a) {a : ℝ | 0 ≤ a} 0 := fun h => by
  have d := h.hasDerivWithinAt.mul h.hasDerivWithinAt
  have e : HasDerivWithinAt (fun a : ℝ => a) 1 {a : ℝ | 0 ≤ a} 0 := hasDerivWithinAt_id _ _
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    (d.congr (fun x hx => (Real.mul_self_sqrt hx).symm) (by simp)) e
  simp at this
private theorem regular : RegularExcept (fun a : ℝ => 0 ≤ a) (fun a => √a) 0 :=
  ⟨fun _ _ h => Real.contDiffAt_sqrt h⟩

theorem well_defined : PartialUnary.WellDefined (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) := not_closed no

theorem identity : ¬ PartialUnary.Identity (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive : ¬ PartialUnary.Involutive (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  ⟨1, one⟩

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_antiIdentity one

theorem constant : ¬ PartialUnary.Constant (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_constant one (b := 0) (by simp)

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_idempotent sixteen fun h => by
  have := h.2.symm.trans four.2; norm_num at this

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_unipotent one one no

theorem injective : PartialUnary.Injective (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun a b x ⟨h, e⟩ ⟨k, i⟩ => (Real.sqrt_inj h k).mp (e.trans i.symm)

theorem surjective : ¬ PartialUnary.Surjective (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, _, h⟩ := h (-1); linarith [Real.sqrt_nonneg x]

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) := fun p => by
  -- from 4: 2, √2, √√2… is never more than 2 again
  have small : ∀ n y, PartialUnary.Power (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 16 (n + 1) y → y ≤ 4 :=
    fun n => by
      induction n with
      | zero => rintro y ⟨_, rfl, h⟩; exact (h.2.symm.trans sixteen.2).le
      | succ n ih =>
        rintro y ⟨z, h, _, rfl⟩
        exact (Real.sqrt_le_sqrt (ih z h)).trans (four.2.le.trans (by norm_num))
  obtain ⟨n, p⟩ := p 16
  obtain ⟨z, h, _, e⟩ := (p 4).mpr sixteen
  have := (Real.sqrt_le_sqrt (small n z h)).trans four.2.le
  rw [e] at this; norm_num at this

theorem increasing : PartialUnary.Increasing (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨_, e⟩ ⟨_, i⟩ l => by
  subst e i; exact Real.sqrt_le_sqrt l

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨_, i⟩ l => by
  subst e i; exact Real.sqrt_lt_sqrt h l

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_decreasing zero one (by norm_num) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing zero one (by norm_num) (by norm_num)

theorem even : ¬ PartialUnary.Even (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_even one fun h => no h.1

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_odd one fun h => no h.1

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_periodic injective one

theorem additive : ¬ PartialUnary.Additive (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_additive one one fun h => two (by have := h.2; norm_num at this; exact this)

theorem multiplicative : PartialUnary.Multiplicative (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ =>
  ⟨mul_nonneg h k, by rw [Real.sqrt_mul h, e, i]⟩

theorem subadditive : PartialUnary.Subadditive (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ => ⟨_, ⟨add_nonneg h k, rfl⟩, by
  rw [← e, ← i, Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt h, Real.sq_sqrt k]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

theorem convex : ¬ PartialUnary.Convex (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_convex zero four (t := 3 / 4) (by norm_num) fun _ => by norm_num

theorem continuous : PartialUnary.Continuous (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  Domains.continuous Real.continuous_sqrt.continuousOn

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_differentiable le_rfl steep

theorem differentiable_except :
    PartialUnary.Except.Differentiable (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 0 :=
  regular.differentiable

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_continuouslyDifferentiable le_rfl steep

theorem continuously_differentiable_except :
    PartialUnary.Except.ContinuouslyDifferentiable (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 0 :=
  regular.continuouslyDifferentiable

theorem smooth : ¬ PartialUnary.Smooth (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_smooth le_rfl steep

theorem smooth_except : PartialUnary.Except.Smooth (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 0 :=
  regular.smooth

theorem analytic : ¬ PartialUnary.Analytic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  not_analytic le_rfl steep

theorem analytic_except :
    PartialUnary.Except.Analytic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) 0 := regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  Twice.two 0 1 (zero) (one) (zero_ne_one)

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  by
  obtain ⟨x, h, inj⟩ := Orbits.root_down (n := 2) (by norm_num)
  refine Orbits.partial well_defined x (fun k => ?_) inj
  have p : 0 ≤ x (k + 1) := by linarith [(h (k + 1)).1]
  exact ⟨by linarith [(h k).1], by rw [(h k).2]; exact Real.sqrt_sq p⟩

theorem exponential : ¬ PartialUnary.Exponential (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined zero one one_ne_zero

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined one one_ne_zero

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h 4 2 ⟨by norm_num, by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le⟩) (by norm_num)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 1 1 1 ⟨zero_le_one, Real.sqrt_one⟩ ⟨zero_le_one, Real.sqrt_one⟩
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 1 by norm_num)
  rw [k] at this; nlinarith

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨(|n| + 1) ^ 2, |n| + 1, ⟨by positivity, Real.sqrt_sq (by positivity)⟩, by linarith [le_abs_self n]⟩

theorem concave : PartialUnary.Concave (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  fun a b t x y ⟨ha, hx⟩ ⟨hb, hy⟩ ⟨t0, t1⟩ => by
  have s0 : 0 ≤ 1 - t := sub_nonneg.mpr t1
  refine ⟨_, ⟨by positivity, rfl⟩, Real.le_sqrt_of_sq_le ?_⟩
  have h := Real.sq_sqrt ha; have k := Real.sq_sqrt hb
  rw [hx] at h; rw [hy] at k
  rw [← h, ← k]
  nlinarith [mul_nonneg (mul_nonneg t0 s0) (sq_nonneg (x - y))]

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) ⟨zero_le_one, Real.sqrt_one⟩ (b := 4) (y := 2) ⟨by norm_num, by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le⟩ (by norm_num [Real.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  Slopes.root le_rfl fun x h => ⟨by positivity, Real.sqrt_sq h⟩

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  Slopes.root_uniform two_ne_zero fun _ _ => Slopes.sqrt_power

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => n ^ 2) (fun n => n) (fun n => by exact_mod_cast FarAway.power_up n (k := 2) (by norm_num)) (fun n => ⟨by positivity, Real.sqrt_sq n.cast_nonneg⟩) (fun n => le_rfl))
    (FarAway.below 0 fun a x e => e.1)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  FarAway.not_oblique_real
    (FarAway.slow_up (fun n => n ^ 2) (fun n => n) (fun n => by exact_mod_cast FarAway.power_up n (k := 2) (by norm_num)) (fun n => ⟨by positivity, Real.sqrt_sq n.cast_nonneg⟩) fun n => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast FarAway.power_big n (k := 2) (by norm_num))
    (FarAway.below_slant 0 fun a x e => e.1)

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 0 ≤ a ∧ √a = b : ℝ → ℝ → Prop) :=
  FarAway.continuous_part fun _ => Real.continuous_sqrt.continuousAt

end unary.real.sqrt
