import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.ExactRoots
import Odbas.FarAway
import Odbas.RationalAsymptotes
import Odbas.RationalSlopes
import Odbas.RealOrbits
import Odbas.Reals
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℚ, ³√…) -/

namespace unary.rat.cbrt
open Odbas Odbas.ExactRoots

private theorem roots : Roots (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) (fun b => True) 3 where
  iff a b := ⟨fun h => ⟨trivial, h⟩, And.right⟩
  mono := fun a _ b _ l => (by decide : Odd 3).strictMono_pow l
  two_le := by decide
  one := trivial
  two := trivial
  mul _ _ := trivial
private theorem no (b : ℚ) : ¬ (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) 2 b := fun h =>
  whole three_pos cube_int b h

theorem well_defined : PartialUnary.WellDefined (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  ExactRoots.wellDefined roots

theorem injective : PartialUnary.Injective (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  ExactRoots.injective roots

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  ExactRoots.hasFixedPoint roots

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  ExactRoots.strictlyIncreasing roots

theorem increasing : PartialUnary.Increasing (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  ExactRoots.increasing roots

theorem multiplicative : PartialUnary.Multiplicative (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  ExactRoots.multiplicative roots

theorem identity : ¬ PartialUnary.Identity (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_identity roots

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_antiIdentity roots

theorem constant : ¬ PartialUnary.Constant (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_constant roots

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_decreasing roots

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_strictlyDecreasing roots

theorem closed : ¬ PartialUnary.Closed (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_closed roots no

theorem involutive : ¬ PartialUnary.Involutive (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_involutive roots no

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_idempotent roots no

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_unipotent roots no

theorem potent : ¬ PartialUnary.Potent (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_potent roots no

theorem additive : ¬ PartialUnary.Additive (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_additive roots no

theorem subadditive : ¬ PartialUnary.Subadditive (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_subadditive roots no

theorem surjective : PartialUnary.Surjective (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun b => ⟨b ^ 3, rfl⟩

theorem periodic : ¬ PartialUnary.Periodic (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_periodic roots

theorem even : ¬ PartialUnary.Even (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun h => absurd (h 1 1 (one_pow 3)) (by norm_num)

theorem odd : PartialUnary.Odd (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun a x h => by rw [← h]; exact (by decide : Odd 3).neg_pow x

theorem convex : ¬ PartialUnary.Convex (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  not_convex roots no

theorem continuous : PartialUnary.Continuous (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  continuous_of_real (g := Reals.cbrt)
    (fun a x h => Reals.cbrt_eq (by rw [← h]; push_cast; rfl))
    fun a _ _ => Reals.cbrt_continuous.continuousAt

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem eventually_periodic : PartialUnary.EventuallyPeriodic (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  Orbits.rat_roots well_defined (by norm_num) (fun a b h => ⟨h, fun e => by rw [← h, e]; norm_num⟩)

theorem exponential : ¬ PartialUnary.Exponential (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined (x := 1) (a := 1) (by norm_num) (by norm_num) (by norm_num)

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (x := 1) (by norm_num) (by norm_num)

theorem extensive : ¬ PartialUnary.Extensive (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun h => absurd (h 8 2 (by norm_num)) (by norm_num)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 1 1 1 1 (by norm_num) (by norm_num)
  have l : (2 : ℚ) ≤ v := by linarith
  have := pow_le_pow_left₀ (by norm_num) l 3
  have k : v ^ 3 = 1 + 1 := k
  rw [k] at this; norm_num at this

theorem bounded : ¬ PartialUnary.Bounded (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  Bounds.of_surjective_part surjective

theorem concave : ¬ PartialUnary.Concave (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h (-1) 0 (1 / 2) (-1) 0 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have k : v ^ 3 = -1 / 2 := k.trans (by norm_num)
  have l : -1 / 2 ≤ v := by linarith
  have : (-1 / 2 : ℚ) ^ 3 ≤ v ^ 3 := (show Odd 3 by decide).strictMono_pow.monotone l
  rw [k] at this; norm_num at this

theorem isometry : ¬ PartialUnary.Isometry (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) (by norm_num) (b := 8) (y := 2) (by norm_num) (by norm_num [Rat.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  RationalSlopes.root (k := 3) (by decide) fun _ _ => rfl

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  RationalSlopes.cbrt_uniform

theorem differentiable : ¬ PartialUnary.Differentiable (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  RationalSlopes.not_differentiable (k := 3) (by decide) fun _ _ => rfl

theorem continuously_differentiable :
    ¬ PartialUnary.ContinuouslyDifferentiable (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun ⟨g, e, h⟩ => differentiable ⟨g, e, h.differentiableOn one_ne_zero⟩

theorem smooth : ¬ PartialUnary.Smooth (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun ⟨g, e, h⟩ => differentiable ⟨g, e, h.differentiableOn (by simp)⟩

theorem analytic : ¬ PartialUnary.Analytic (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  fun ⟨g, e, h⟩ => differentiable ⟨g, e, h.differentiableOn⟩

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  FarAway.modest 0 1 fun a x e => FarAway.root_small (k := 3) (by norm_num) e

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n ^ 3) (fun n => n) (FarAway.up (fun n => by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => rfl) fun n => by simp)
    (FarAway.flees_on FarAway.rat (fun n => -n ^ 3) (fun n => -n) (FarAway.down fun n => neg_le_neg (by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => by ring) fun n => by simp)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => b ^ 3 = a : ℚ → ℚ → Prop) :=
  FarAway.not_oblique_rat
    (FarAway.slow_on FarAway.rat FarAway.rat_top (fun n => n ^ 3) (fun n => n) (FarAway.up (fun n => by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => rfl) fun n => by
      simp only [Rat.cast_pow, Rat.cast_natCast, norm_pow, Real.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num))
    (FarAway.slow_on FarAway.rat FarAway.rat_bot (fun n => -n ^ 3) (fun n => -n) (FarAway.down fun n => neg_le_neg (by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => by ring) fun n => by
      simp only [Rat.cast_neg, norm_neg, Rat.cast_pow, Rat.cast_natCast, norm_pow, Real.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num))

end unary.rat.cbrt
