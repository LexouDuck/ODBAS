import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.ExactRoots
import Odbas.FarAway
import Odbas.Radicable
import Odbas.RationalAsymptotes
import Odbas.RationalSlopes
import Odbas.RealOrbits
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℚ, ⁴√…) -/

namespace unary.rat.fourth_root
open Odbas Odbas.ExactRoots

private theorem roots : Roots (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) (fun b => 0 ≤ b) 4 where
  iff a b := Iff.rfl
  mono := fun a h b _ l => pow_lt_pow_left₀ l h four_ne_zero
  two_le := by decide
  one := zero_le_one
  two := zero_le_two
  mul h k := mul_nonneg h k
private theorem no (b : ℚ) : ¬ (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) 2 b := fun h =>
  whole four_pos fourth_int b (h.2)

theorem well_defined : PartialUnary.WellDefined (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  ExactRoots.wellDefined roots

theorem injective : PartialUnary.Injective (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  ExactRoots.injective roots

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  ExactRoots.hasFixedPoint roots

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  ExactRoots.strictlyIncreasing roots

theorem increasing : PartialUnary.Increasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  ExactRoots.increasing roots

theorem multiplicative :
    PartialUnary.Multiplicative (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  ExactRoots.multiplicative roots

theorem identity : ¬ PartialUnary.Identity (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_identity roots

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_antiIdentity roots

theorem constant : ¬ PartialUnary.Constant (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_constant roots

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_decreasing roots

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_strictlyDecreasing roots

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_closed roots no

theorem involutive : ¬ PartialUnary.Involutive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_involutive roots no

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_idempotent roots no

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_unipotent roots no

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_potent roots no

theorem additive : ¬ PartialUnary.Additive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_additive roots no

theorem subadditive : ¬ PartialUnary.Subadditive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_subadditive roots no

theorem surjective : ¬ PartialUnary.Surjective (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨a, h, _⟩ := h (-1); exact absurd h (by decide)

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_periodic roots

theorem even : ¬ PartialUnary.Even (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun h => absurd ((roots.iff _ _).mp (h 1 1 (at_one roots))).2 (by norm_num)

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun h => absurd ((roots.iff _ _).mp (h 1 1 (at_one roots))).1 (by norm_num)

theorem convex : ¬ PartialUnary.Convex (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  not_convex roots no

theorem continuous : PartialUnary.Continuous (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  continuous_of_real (g := fun a => √(√a))
    (fun a x h => by
      have x0 : (0 : ℝ) ≤ x := by exact_mod_cast h.1
      rw [← h.2]; push_cast
      rw [show (x : ℝ) ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq x0])
    fun a _ _ => (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousAt

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  Orbits.rat_roots well_defined (by norm_num) (fun a b h => ⟨h.2, fun e => by have := h.1; rw [e] at this; norm_num at this⟩)

theorem exponential : ¬ PartialUnary.Exponential (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined (x := 1) (a := 1) (by norm_num) (by norm_num) (by norm_num)

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (x := 1) (by norm_num) (by norm_num)

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun h => absurd (h 16 2 (by norm_num)) (by norm_num)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun h => by
  -- 1 + 1 has no root among the rational numbers
  obtain ⟨v, ⟨p, k⟩, l⟩ := h 1 1 1 1 (by norm_num) (by norm_num)
  exact Radicable.two_ne v (by nlinarith)

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨((⌈n⌉₊ + 1 : ℕ) : ℚ) ^ 4, (⌈n⌉₊ + 1 : ℕ), ⟨Nat.cast_nonneg _, rfl⟩, (Nat.le_ceil n).trans_lt (by push_cast; linarith)⟩

theorem concave : ¬ PartialUnary.Concave (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 1 0 (1 / 2) 1 0 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  obtain ⟨_, k⟩ := k
  norm_num at k
  exact Radicable.two_ne (2 * v ^ 2) (by nlinarith)

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) (by norm_num) (b := 16) (y := 2) (by norm_num) (by norm_num [Rat.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  RationalSlopes.root (k := 4) (by decide) fun _ h => ⟨h, rfl⟩

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  RationalSlopes.root_uniform four_ne_zero

theorem differentiable : ¬ PartialUnary.Differentiable (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  RationalSlopes.not_differentiable (k := 4) (by decide) fun _ h => ⟨h, rfl⟩

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun ⟨g, e, h⟩ => differentiable ⟨g, e, h.differentiableOn one_ne_zero⟩

theorem smooth : ¬ PartialUnary.Smooth (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun ⟨g, e, h⟩ => differentiable ⟨g, e, h.differentiableOn (by simp)⟩

theorem analytic : ¬ PartialUnary.Analytic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  fun ⟨g, e, h⟩ => differentiable ⟨g, e, h.differentiableOn⟩

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  FarAway.modest 0 1 fun a x e => FarAway.root_small (k := 4) (by norm_num) e.2

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n ^ 4) (fun n => n) (FarAway.up (fun n => by exact_mod_cast FarAway.power_up n (k := 4) (by norm_num))) (fun n => ⟨n.cast_nonneg, rfl⟩) fun n => by simp)
    (FarAway.nothing (FarAway.negative fun a x e => e.2 ▸ by positivity))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℚ → ℚ → Prop) :=
  FarAway.not_oblique_rat
    (FarAway.slow_on FarAway.rat FarAway.rat_top (fun n => n ^ 4) (fun n => n) (FarAway.up (fun n => by exact_mod_cast FarAway.power_up n (k := 4) (by norm_num))) (fun n => ⟨n.cast_nonneg, rfl⟩) fun n => by
      simp only [Rat.cast_pow, Rat.cast_natCast, norm_pow, Real.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num))
    (FarAway.nothing_slant (FarAway.negative fun a x e => e.2 ▸ by positivity))

end unary.rat.fourth_root
