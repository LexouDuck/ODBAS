import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.Domains
import Odbas.Hyperbolic
import Odbas.NearMisses
import Odbas.RealAsymptotes
import Odbas.RealOrbits
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice
import Proofs.unary.real.cosh

/-! (ℝ, arcosh) -/

namespace unary.real.arcosh
open Odbas Odbas.Domains Odbas.Climbing Odbas.Hyperbolic

private theorem one : (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) 1 0 := ⟨le_rfl, Real.arcosh_zero⟩
private theorem reach {x : ℝ} (h : 0 ≤ x) : (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) (Real.cosh x) x := ⟨Real.one_le_cosh x, Real.arcosh_cosh h⟩
private theorem no : ¬ (1 : ℝ) ≤ 0 := by norm_num
private theorem injective' : PartialUnary.Injective (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) := fun _ _ _ h k =>
  Real.arcosh_injOn h.1 k.1 (h.2.trans k.2.symm)
private theorem climbs {a b x y : ℝ} (h : (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) a x)
    (k : (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) b y) (l : a < b) : x < y := by
  rw [← h.2, ← k.2]; exact Real.strictMonoOn_arcosh (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le k.1) l
private theorem up : Real.cosh 0 < Real.cosh 1 := Real.cosh_zero ▸ one_lt_cosh_one
private theorem regular : RegularExcept (fun a : ℝ => 1 ≤ a) Real.arcosh 1 :=
  ⟨fun _ h n => Real.contDiffAt_arcosh (lt_of_le_of_ne h (Ne.symm n))⟩
/-- Otherwise, the slope of cosh(arcosh(x)) at 1 would be 0, since that of cosh at 0 is. But it is x. -/
private theorem vertical : ¬ DifferentiableWithinAt ℝ Real.arcosh {a | 1 ≤ a} 1 := fun h => by
  have c := (Real.hasDerivAt_cosh (Real.arcosh 1)).comp_hasDerivWithinAt 1 h.hasDerivWithinAt
  rw [Real.arcosh_zero, Real.sinh_zero, zero_mul] at c
  have i : HasDerivWithinAt (fun x : ℝ => x) 0 {a | 1 ≤ a} 1 :=
    c.congr (fun x hx => (Real.cosh_arcosh hx).symm) (Real.cosh_arcosh le_rfl).symm
  exact zero_ne_one ((uniqueDiffOn_Ici (1 : ℝ) 1 Set.self_mem_Ici).eq_deriv _ i (hasDerivWithinAt_id 1 _))

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) := wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_closed no

theorem identity : ¬ PartialUnary.Identity (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun ⟨x, h, e⟩ => (self_lt_cosh x).ne' (by rw [← congrArg Real.cosh e, Real.cosh_arcosh h])

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun x ⟨h, e⟩ => (self_lt_cosh x).ne' (by rw [← congrArg Real.cosh e, Real.cosh_arcosh h])

theorem constant : ¬ PartialUnary.Constant (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_constant one (b := Real.cosh 1) fun h => zero_ne_one (h.2.symm.trans (reach zero_le_one).2)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_idempotent one fun h => no h.1

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_unipotent (reach zero_le_one) one no

theorem potent : ¬ PartialUnary.Potent (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_potent one no

theorem injective : PartialUnary.Injective (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  injective'

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨_, h, e⟩ := h (-1); linarith [Real.arcosh_nonneg h]

theorem increasing :
    PartialUnary.Increasing (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun a b x y h k l => by
  rcases l.eq_or_lt with rfl | l
  · exact (h.2.symm.trans k.2).le
  · exact (climbs h k l).le

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun _ _ _ _ => climbs

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_decreasing (reach le_rfl) (reach zero_le_one) up.le (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing (reach le_rfl) (reach zero_le_one) up (by norm_num)

theorem even : ¬ PartialUnary.Even (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_even one fun h => absurd h.1 (by norm_num)

theorem odd : ¬ PartialUnary.Odd (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_odd one fun h => absurd h.1 (by norm_num)

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_periodic injective' one

theorem additive : ¬ PartialUnary.Additive (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_additive one one fun h => (climbs one (value (by norm_num)) (by norm_num)).ne' (h.2.trans (add_zero 0))

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_subadditive one one fun h k =>
  (climbs one (value h) (by norm_num)).not_ge (k.trans (add_zero 0).le)

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_multiplicative one (reach zero_le_one) fun h => by
  rw [one_mul, zero_mul] at h; exact zero_ne_one (h.2.symm.trans (reach zero_le_one).2)

theorem convex : ¬ PartialUnary.Convex (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_convex one (reach zero_le_two) (t := 1 / 2) (by norm_num) fun h k => by
  have c : 1 / 2 * 1 + (1 - 1 / 2) * Real.cosh 2 = Real.cosh 1 * Real.cosh 1 := by
    have := Real.cosh_two_mul 1; rw [mul_one, Real.sinh_sq] at this; rw [this]; ring
  rw [c] at h k
  have := climbs (reach zero_le_one) (value h) (by nlinarith [one_lt_cosh_one]); linarith

theorem continuous :
    PartialUnary.Continuous (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  Domains.continuous Real.continuousOn_arcosh

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_differentiable (a := 1) le_rfl vertical

theorem differentiable_except :
    PartialUnary.Except.Differentiable (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) 1 :=
  regular.differentiable

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_continuouslyDifferentiable (a := 1) le_rfl vertical

theorem continuously_differentiable_except :
    PartialUnary.Except.ContinuouslyDifferentiable (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) 1 :=
  regular.continuouslyDifferentiable

theorem smooth : ¬ PartialUnary.Smooth (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_smooth (a := 1) le_rfl vertical

theorem smooth_except :
    PartialUnary.Except.Smooth (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) 1 :=
  regular.smooth

theorem analytic : ¬ PartialUnary.Analytic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  not_analytic (a := 1) le_rfl vertical

theorem analytic_except :
    PartialUnary.Except.Analytic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) 1 :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  Orbits.arcosh_ends

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by rw [mul_zero] at h; have := injective' _ _ _ h one; norm_num at this

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic (reach zero_le_one) (reach zero_le_one) fun h => by
    -- cosh(2) = 2 cosh(1)² − 1
    have e := injective' _ _ _ h (reach (by norm_num))
    rw [one_add_one_eq_two, show (2 : ℝ) = 2 * 1 by norm_num, Real.cosh_two_mul, Real.sinh_sq] at e
    nlinarith [Real.one_lt_cosh.mpr (one_ne_zero (α := ℝ))]

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun h => by
  have := h 1 0 ⟨le_rfl, Real.arcosh_zero⟩
  norm_num at this

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun h => by
  -- cosh(2x) = 2cosh²(x) − 1 is more than 2cosh(x), when cosh(x) is 2
  have c : Real.cosh (Real.arcosh 2) = 2 := Real.cosh_arcosh (by norm_num)
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 2 2 _ _ ⟨by norm_num, rfl⟩ ⟨by norm_num, rfl⟩
  rw [← k, ← two_mul] at l
  have n := Real.arcosh_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have := Real.cosh_le_cosh.mpr (show |2 * Real.arcosh 2| ≤ |Real.arcosh (2 + 2)| by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.arcosh_nonneg (by norm_num))]; exact l)
  rw [Real.cosh_two_mul, Real.sinh_sq, c, Real.cosh_arcosh (by norm_num)] at this
  norm_num at this

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨Real.cosh (|n| + 1), |n| + 1, ⟨Real.one_le_cosh _, Real.arcosh_cosh (by positivity)⟩, by linarith [le_abs_self n]⟩

theorem concave : PartialUnary.Concave (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  fun a b t x y ⟨ha, hx⟩ ⟨hb, hy⟩ ⟨t0, t1⟩ => by
  have s0 : 0 ≤ 1 - t := sub_nonneg.mpr t1
  have c : 1 ≤ t * a + (1 - t) * b := by nlinarith
  refine ⟨_, ⟨c, rfl⟩, ?_⟩
  have x0 := Real.arcosh_nonneg ha; rw [hx] at x0
  have y0 := Real.arcosh_nonneg hb; rw [hy] at y0
  have h := Real.cosh_arcosh ha; rw [hx] at h
  have k := Real.cosh_arcosh hb; rw [hy] at k
  have v := unary.real.cosh.convex x y t ⟨t0, t1⟩
  rw [h, k, ← Real.cosh_arcosh c, Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (Real.arcosh_nonneg c)] at v
  exact v

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := Real.cosh 2) (x := 2) ⟨Real.one_le_cosh 2, Real.arcosh_cosh (by norm_num)⟩ (b := 1) (y := 0) ⟨le_rfl, Real.arcosh_zero⟩ (by
    have := Real.self_lt_sinh_iff.mpr one_pos
    have e : Real.cosh 2 = 2 * Real.sinh 1 ^ 2 + 1 := by
      rw [show (2 : ℝ) = 2 * 1 by norm_num, Real.cosh_two_mul, Real.cosh_sq]; ring
    have l : 3 < Real.cosh 2 := by rw [e]; nlinarith
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (show 0 < Real.cosh 2 - 1 by linarith)]; norm_num; intro; linarith)

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  Slopes.arcosh

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  Slopes.arcosh_uniform

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => Real.cosh (4 * n)) (fun n => 4 * n) FarAway.cosh_up (fun n => ⟨Real.one_le_cosh _, Real.arcosh_cosh (by positivity)⟩) FarAway.four)
    (FarAway.below 1 fun a x e => e.1)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  FarAway.not_oblique_real
    (FarAway.slow_up (fun n => Real.cosh (4 * n)) (fun n => 4 * n) FarAway.cosh_up (fun n => ⟨Real.one_le_cosh _, Real.arcosh_cosh (by positivity)⟩) fun n => by
      rw [abs_of_nonneg (by positivity)]; exact FarAway.cosh_big n)
    (FarAway.below_slant 1 fun a x e => e.1)

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 1 ≤ a ∧ Real.arcosh a = b : ℝ → ℝ → Prop) :=
  FarAway.modest 0 0 fun a x e => by
  have x0 := Real.arcosh_nonneg e.1
  have := Real.self_le_sinh_iff.mpr x0; have := (Real.sinh_lt_cosh (Real.arcosh a)).le; rw [Real.cosh_arcosh e.1] at this
  rw [← e.2, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg x0, abs_of_nonneg (by linarith [e.1])]; linarith

end unary.real.arcosh
