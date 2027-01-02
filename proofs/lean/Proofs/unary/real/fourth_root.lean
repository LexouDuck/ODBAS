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

/-! (ℝ, ⁴√…) -/

namespace unary.real.fourth_root
open Odbas Odbas.Domains

private theorem pow {b : ℝ} (h : 0 ≤ b) : √(√(b ^ 4)) = b := by
  rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg b), Real.sqrt_sq h]
private theorem back {a : ℝ} (h : 0 ≤ a) : √(√a) ^ 4 = a := by
  rw [show √(√a) ^ 4 = (√(√a) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg a), Real.sq_sqrt h]
private theorem inj {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) (e : √(√a) = √(√b)) : a = b := by
  rw [← back h, e, back k]
private theorem zero : (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 0 0 := ⟨le_rfl, by simp⟩
private theorem one : (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 1 1 := ⟨zero_le_one, by simp⟩
private theorem sixteen : (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 16 2 :=
  ⟨by norm_num, by rw [show (16 : ℝ) = 2 ^ 4 by norm_num]; exact pow zero_le_two⟩
private theorem two : √(√2) ≠ 2 := fun h => by
  have := back (zero_le_two (α := ℝ)); rw [h] at this; norm_num at this
private theorem no : ¬ (0 : ℝ) ≤ -1 := by norm_num
/-- The fourth power of ⁴√ would have a slope of 4 × (⁴√0)³ × ⁴√'(0) = 0 at 0, but it is that of x. -/
private theorem steep : ¬ DifferentiableWithinAt ℝ (fun a => √(√a)) {a : ℝ | 0 ≤ a} 0 := fun h => by
  have d := h.hasDerivWithinAt.pow 4
  have e : HasDerivWithinAt (fun a : ℝ => a) 1 {a : ℝ | 0 ≤ a} 0 := hasDerivWithinAt_id _ _
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    (d.congr (fun x hx => (back hx).symm) (by simp)) e
  simp at this
private theorem regular : RegularExcept (fun a : ℝ => 0 ≤ a) (fun a => √(√a)) 0 :=
  ⟨fun _ h n => (Real.contDiffAt_sqrt n).sqrt (Real.sqrt_pos.mpr (lt_of_le_of_ne h n.symm)).ne'⟩

theorem well_defined : PartialUnary.WellDefined (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) := not_closed no

theorem identity : ¬ PartialUnary.Identity (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_identity no

theorem involutive : ¬ PartialUnary.Involutive (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_involutive no

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  ⟨1, one⟩

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_antiIdentity one

theorem constant : ¬ PartialUnary.Constant (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_constant one (b := 0) (by simp)

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_idempotent sixteen fun h => two h.2

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_unipotent one one no

theorem injective : PartialUnary.Injective (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun a b x ⟨h, e⟩ ⟨k, i⟩ => inj h k (e.trans i.symm)

theorem surjective : ¬ PartialUnary.Surjective (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, _, h⟩ := h (-1); linarith [Real.sqrt_nonneg (√x)]

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun p => by
  -- from 16: 2, and then always less than 2
  have small : ∀ n y, PartialUnary.Power (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 16 (n + 1) y → y ≤ 2 := fun n => by
    induction n with
    | zero => rintro y ⟨_, rfl, h⟩; exact (h.2.symm.trans sixteen.2).le
    | succ n ih =>
      rintro y ⟨z, h, _, rfl⟩
      exact (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((ih z h).trans (by norm_num)))).trans sixteen.2.le
  obtain ⟨n, p⟩ := p 16
  obtain ⟨z, h, _, e⟩ := (p 2).mpr sixteen
  have := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (small n z h))
  rw [e] at this
  have k := pow_le_pow_left₀ zero_le_two this 4
  rw [back zero_le_two] at k; norm_num at k

theorem increasing : PartialUnary.Increasing (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨_, e⟩ ⟨_, i⟩ l => by
  subst e i; exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt l)

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨_, i⟩ l => by
  subst e i; exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg a) (Real.sqrt_lt_sqrt h l)

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_decreasing zero one (by norm_num) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing zero one (by norm_num) (by norm_num)

theorem even : ¬ PartialUnary.Even (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_even one fun h => no h.1

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_odd one fun h => no h.1

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_periodic injective one

theorem additive : ¬ PartialUnary.Additive (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_additive one one fun h => two (by have := h.2; norm_num at this; exact this)

theorem multiplicative : PartialUnary.Multiplicative (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ =>
  ⟨mul_nonneg h k, by rw [Real.sqrt_mul h, Real.sqrt_mul (Real.sqrt_nonneg a), e, i]⟩

theorem subadditive : PartialUnary.Subadditive (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ => ⟨_, ⟨add_nonneg h k, rfl⟩, by
  have sub {p q : ℝ} (h : 0 ≤ p) (k : 0 ≤ q) : √(p + q) ≤ √p + √q := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt h, Real.sq_sqrt k]
    linarith [mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)]
  rw [← e, ← i]
  exact (Real.sqrt_le_sqrt (sub h k)).trans (sub (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))⟩

theorem convex : ¬ PartialUnary.Convex (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_convex zero sixteen (t := 15 / 16) (by norm_num) fun _ => by norm_num

theorem continuous : PartialUnary.Continuous (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  Domains.continuous (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn

theorem differentiable :
    ¬ PartialUnary.Differentiable (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_differentiable le_rfl steep

theorem differentiable_except :
    PartialUnary.Except.Differentiable (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 0 :=
  regular.differentiable

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_continuouslyDifferentiable le_rfl steep

theorem continuously_differentiable_except :
    PartialUnary.Except.ContinuouslyDifferentiable (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 0 :=
  regular.continuouslyDifferentiable

theorem smooth : ¬ PartialUnary.Smooth (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_smooth le_rfl steep

theorem smooth_except : PartialUnary.Except.Smooth (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 0 :=
  regular.smooth

theorem analytic : ¬ PartialUnary.Analytic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  not_analytic le_rfl steep

theorem analytic_except :
    PartialUnary.Except.Analytic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) 0 := regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  Twice.two 0 1 (zero) (one) (zero_ne_one)

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  by
  obtain ⟨x, h, inj⟩ := Orbits.root_down (n := 4) (by norm_num)
  refine Orbits.partial well_defined x (fun k => ?_) inj
  have p : 0 ≤ x (k + 1) := by linarith [(h (k + 1)).1]
  exact ⟨by linarith [(h k).1], by rw [(h k).2, show x (k + 1) ^ 4 = (x (k + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq p]⟩

theorem exponential : ¬ PartialUnary.Exponential (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined zero one one_ne_zero

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined one one_ne_zero

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h 16 2 ⟨by norm_num, by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le⟩) (by norm_num)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun h => by
  have o : √(√(1 : ℝ)) = 1 := by rw [Real.sqrt_one, Real.sqrt_one]
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 1 1 1 ⟨zero_le_one, o⟩ ⟨zero_le_one, o⟩
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 1 by norm_num)
  have b := Real.sq_sqrt (Real.sqrt_nonneg (1 + 1))
  rw [k] at b
  have c : 4 ≤ √(1 + 1) := by rw [← b]; nlinarith
  nlinarith

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨((|n| + 1) ^ 2) ^ 2, |n| + 1, ⟨by positivity, by rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]⟩, by linarith [le_abs_self n]⟩

theorem concave : PartialUnary.Concave (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  fun a b t x y ⟨ha, hx⟩ ⟨hb, hy⟩ ⟨t0, t1⟩ => by
  have s0 : 0 ≤ 1 - t := sub_nonneg.mpr t1
  have root {a x : ℝ} (ha : 0 ≤ a) (hx : √(√a) = x) : 0 ≤ x ∧ x ^ 4 = a := by
    refine ⟨hx ▸ Real.sqrt_nonneg _, ?_⟩
    rw [← hx, show √(√a) ^ 4 = (√(√a) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha]
  obtain ⟨x0, h⟩ := root ha hx
  obtain ⟨y0, k⟩ := root hb hy
  refine ⟨_, ⟨by positivity, rfl⟩, Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)⟩
  have := (convexOn_pow 4).2 (show x ∈ Set.Ici (0 : ℝ) from x0) (show y ∈ Set.Ici (0 : ℝ) from y0) t0 s0 (by ring)
  simp only [smul_eq_mul] at this
  rw [← pow_mul, ← h, ← k]; exact this

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) ⟨zero_le_one, by rw [Real.sqrt_one, Real.sqrt_one]⟩ (b := 16) (y := 2) ⟨by norm_num, by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le⟩ (by norm_num [Real.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  Slopes.root (k := 4) (by decide) Slopes.power_fourth_root

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  Slopes.root_uniform four_ne_zero fun _ _ => Slopes.fourth_root_power

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => n ^ 4) (fun n => n) (fun n => by exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)) (fun n => Slopes.power_fourth_root n n.cast_nonneg) (fun n => le_rfl))
    (FarAway.below 0 fun a x e => e.1)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  FarAway.not_oblique_real
    (FarAway.slow_up (fun n => n ^ 4) (fun n => n) (fun n => by exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)) (fun n => Slopes.power_fourth_root n n.cast_nonneg) fun n => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num))
    (FarAway.below_slant 0 fun a x e => e.1)

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 0 ≤ a ∧ √(√a) = b : ℝ → ℝ → Prop) :=
  FarAway.continuous_part fun _ => (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousAt

end unary.real.fourth_root
