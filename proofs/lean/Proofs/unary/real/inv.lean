import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.ComplexOrbits
import Odbas.Domains
import Odbas.FarAway
import Odbas.NearMisses
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, …⁻¹) -/

namespace unary.real.inv
open Odbas Odbas.Domains

private theorem one : (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) 1 1 := by norm_num
private theorem minus : (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) (-1) (-1) := by norm_num
private theorem two : (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) 2 (1 / 2) := by norm_num
private theorem injective' {a b x : ℝ} (h : a ≠ 0 ∧ a⁻¹ = x) (k : b ≠ 0 ∧ b⁻¹ = x) : a = b :=
  inv_injective (h.2.trans k.2.symm)
private theorem regular : Regular (fun a : ℝ => a ≠ 0) (·⁻¹) := ⟨fun _ h => contDiffAt_inv _ h⟩

theorem well_defined : PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_closed (a := 0) (not_not.mpr rfl)

theorem closed_except : PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) 0 :=
  fun a h => ⟨a⁻¹, h, rfl⟩

theorem identity : ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_identity (a := 0) (not_not.mpr rfl)

theorem involutive : ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_involutive (a := 0) (not_not.mpr rfl)

theorem involutive_where_defined :
    PartialUnary.WhereDefined.Involutive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a v ⟨h, e⟩ => by
  subst e; exact ⟨inv_ne_zero h, inv_inv a⟩

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨1, one⟩

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_antiIdentity one

theorem constant : ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_constant one (b := 2) (by norm_num)

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_idempotent two (by norm_num)

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_unipotent one one (b := 0) (not_not.mpr rfl)

theorem potent : PartialUnary.Potent (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a => ⟨1, fun v => by
  constructor
  · rintro ⟨_, ⟨_, ⟨_, rfl, h, rfl⟩, _, rfl⟩, _, rfl⟩; exact ⟨h, (inv_inv _).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨a, ⟨a⁻¹, ⟨a, rfl, h, rfl⟩, inv_ne_zero h, inv_inv a⟩, h, rfl⟩⟩

theorem injective : PartialUnary.Injective (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun _ _ _ h k => injective' h k

theorem surjective : ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by obtain ⟨x, d, h⟩ := h 0; exact inv_ne_zero d h

theorem surjective_except :
    PartialUnary.Except.Surjective (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) 0 :=
  fun a h => ⟨a⁻¹, inv_ne_zero h, inv_inv a⟩

theorem increasing : ¬ PartialUnary.Increasing (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_increasing one two (by norm_num) (by norm_num)

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyIncreasing one two (by norm_num) (by norm_num)

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_decreasing minus one (by norm_num) (by norm_num)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_strictlyDecreasing minus one (by norm_num) (by norm_num)

theorem subadditive : ¬ PartialUnary.Subadditive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_subadditive one minus fun h => absurd (add_neg_cancel 1) h

theorem convex : ¬ PartialUnary.Convex (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_convex one minus (t := 1 / 2) (by norm_num) fun h => absurd (by norm_num) h

theorem even : ¬ PartialUnary.Even (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_even one (by norm_num)

theorem odd : PartialUnary.Odd (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a x ⟨h, e⟩ => ⟨neg_ne_zero.mpr h, by rw [inv_neg, e]⟩

theorem periodic : ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_periodic (fun _ _ _ h k => injective' h k) one

theorem additive : ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  not_additive one minus fun h => absurd (add_neg_cancel 1) h.1

theorem multiplicative : PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ =>
  ⟨mul_ne_zero h k, by rw [mul_inv, e, i]⟩

theorem continuous : PartialUnary.Continuous (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.continuous

theorem differentiable : PartialUnary.Differentiable (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.differentiable

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.continuouslyDifferentiable

theorem smooth : PartialUnary.Smooth (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) := regular.smooth

theorem analytic : PartialUnary.Analytic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  regular.analytic

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  Twice.two 1 (-1) (one) (minus) (by norm_num)

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  Orbits.inverse

theorem exponential : ¬ PartialUnary.Exponential (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_exponential one one fun h => by have h := h.2; norm_num at h

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined one one_ne_zero

theorem extensive : ¬ PartialUnary.Extensive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => absurd (h 2 2⁻¹ ⟨two_ne_zero, rfl⟩) (by norm_num)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 1 1 1 ⟨one_ne_zero, inv_one⟩ ⟨one_ne_zero, inv_one⟩
  rw [← k] at l; norm_num at l

theorem bounded : ¬ PartialUnary.Bounded (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨((⌈n⌉₊ + 1 : ℕ) : ℝ)⁻¹, (⌈n⌉₊ + 1 : ℕ), ⟨inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), inv_inv _⟩, (Nat.le_ceil n).trans_lt (by push_cast; linarith)⟩

theorem concave : ¬ PartialUnary.Concave (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 1 (1 / 3) (1 / 2) 1 3 ⟨one_ne_zero, inv_one⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  rw [← k.2] at l; norm_num at l

theorem isometry : ¬ PartialUnary.Isometry (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) ⟨one_ne_zero, inv_one⟩ (b := 2) (y := 2⁻¹) ⟨two_ne_zero, rfl⟩ (by norm_num [Real.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  Slopes.inv

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem horizontally_asymptotic :
    PartialUnary.HorizontallyAsymptotic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨0, _, Set.mem_insert _ _, FarAway.tends_part (Filter.eventually_ne_atTop 0) tendsto_inv_atTop_zero⟩

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  ⟨0, _, Set.mem_insert_of_mem _ rfl, _, Set.mem_insert _ _,
    FarAway.tends_part (Filter.Eventually.mono (p := (0 < ·)) self_mem_nhdsWithin fun _ h => ne_of_gt h) tendsto_inv_nhdsGT_zero⟩

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a ≠ 0 ∧ a⁻¹ = b : ℝ → ℝ → Prop) :=
  FarAway.not_oblique_real
    (FarAway.slow_on FarAway.self FarAway.real_top (fun n => n + 1) (fun n => (n + 1)⁻¹) (FarAway.up fun n => by linarith) (fun n => ⟨by positivity, rfl⟩) FarAway.inv_small)
    (FarAway.slow_on FarAway.self FarAway.real_bot (fun n => -(n + 1)) (fun n => (-(n + 1))⁻¹) (FarAway.down fun n => by linarith) (fun n => ⟨neg_ne_zero.mpr (by positivity), rfl⟩) fun n => by
      simp only [inv_neg, norm_neg]; exact FarAway.inv_small n)

end unary.real.inv
