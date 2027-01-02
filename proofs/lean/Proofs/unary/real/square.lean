import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.ComplexOrbits
import Odbas.FarAway
import Odbas.NumberPowers
import Odbas.Slopes
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.nat.square

/-! (ℝ, …²) -/

namespace unary.real.square
open Odbas

private theorem part : UnaryPart.Of (fun a => a ^ 2 : ℝ → ℝ) (fun a : ℕ => a ^ 2) Nat.cast :=
  ⟨fun h => Nat.cast_injective h, fun m => (Nat.cast_pow m 2).symm⟩

theorem well_defined : Unary.WellDefined (fun a => a ^ 2 : ℝ → ℝ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 2 : ℝ → ℝ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 2 : ℝ → ℝ) := ⟨0, by simp⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ 2 : ℝ → ℝ) :=
  UnaryPart.identity part unary.nat.square.identity

theorem constant : ¬ Unary.Constant (fun a => a ^ 2 : ℝ → ℝ) :=
  UnaryPart.constant part unary.nat.square.constant

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 2 : ℝ → ℝ) :=
  UnaryPart.involutive part unary.nat.square.involutive

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 2 : ℝ → ℝ) :=
  UnaryPart.idempotent part unary.nat.square.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 2 : ℝ → ℝ) :=
  UnaryPart.unipotent part unary.nat.square.unipotent

theorem potent : ¬ Unary.Potent (fun a => a ^ 2 : ℝ → ℝ) :=
  UnaryPart.potent part unary.nat.square.potent

theorem additive : ¬ Unary.Additive (fun a => a ^ 2 : ℝ → ℝ) :=
  UnaryPart.additive part Nat.cast_add unary.nat.square.additive

theorem multiplicative : Unary.Multiplicative (fun a => a ^ 2 : ℝ → ℝ) := fun a b => mul_pow a b 2

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 2 : ℝ → ℝ) := fun ⟨p, n, h⟩ => n <| by
  have h : (0 + p) ^ 2 = 0 ^ 2 := h 0
  rw [zero_add, zero_pow (by decide)] at h; exact pow_eq_zero_iff (by decide) |>.mp h

theorem even : Unary.Even (fun a => a ^ 2 : ℝ → ℝ) := fun a => (by decide : Even 2).neg_pow a

theorem odd : ¬ Unary.Odd (fun a => a ^ 2 : ℝ → ℝ) := fun h => absurd (h 1) (by norm_num)

theorem injective : ¬ Unary.Injective (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => h 1 (-1) (by norm_num) (by norm_num)

theorem increasing : ¬ Unary.Increasing (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => absurd (h (-1) 0 (by norm_num)) (by norm_num)

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => absurd (h (-1) 0 (by norm_num)) (by norm_num)

theorem decreasing : ¬ Unary.Decreasing (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem subadditive : ¬ Unary.Subadditive (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem analytic : Unary.Analytic (fun a => a ^ 2 : ℝ → ℝ) := fun _ => analyticAt_id.pow 2

theorem convex : Unary.Convex (fun a => a ^ 2 : ℝ → ℝ) := fun a b t ⟨h, k⟩ => by
  simpa only [smul_eq_mul] using ((by decide : Even 2).convexOn_pow (𝕜 := ℝ)).2
    (Set.mem_univ a) (Set.mem_univ b) h (sub_nonneg.mpr k) (add_sub_cancel t 1)

theorem surjective : ¬ Unary.Surjective (fun a => a ^ 2 : ℝ → ℝ) := fun h => by
  obtain ⟨x, h⟩ := h (-1)
  have h : x ^ 2 = -1 := h
  linarith [(by decide : Even 2).pow_nonneg x]

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 2 : ℝ → ℝ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic (fun a => a ^ 2 : ℝ → ℝ) :=
  Orbits.powers (K := ℝ) (by norm_num)

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 2 : ℝ → ℝ) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem extensive : ¬ Unary.Extensive (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => absurd (h (1 / 2)) (by norm_num)

theorem superadditive : ¬ Unary.Superadditive (fun a => a ^ 2 : ℝ → ℝ) :=
  fun h => absurd (h 1 (-1)) (by norm_num)

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous (fun a => a ^ 2 : ℝ → ℝ) :=
  Slopes.square

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ 2 : ℝ → ℝ) :=
  FarAway.continuous (by fun_prop)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ 2 : ℝ → ℝ) :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_on FarAway.self (fun n => n) (fun n => n ^ 2) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 2) (by norm_num))
    (FarAway.flees_on FarAway.self (fun n => -n) (fun n => (-n) ^ 2) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 2) (by norm_num)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ 2 : ℝ → ℝ) :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.fast_on FarAway.self FarAway.real_top (fun n => n) (fun n => n ^ 2) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 2) (by norm_num))
    (FarAway.fast_on FarAway.self FarAway.real_bot (fun n => -n) (fun n => (-n) ^ 2) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 2) (by norm_num)))

end unary.real.square
