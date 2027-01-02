import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Rat
import Odbas.Analysis
import Odbas.ComplexOrbits
import Odbas.FarAway
import Odbas.NumberPowers
import Odbas.RationalSlopes
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.nat.fourth_power

/-! (ℚ, …⁴) -/

namespace unary.rat.fourth_power
open Odbas

private theorem part : UnaryPart.Of (fun a => a ^ 4 : ℚ → ℚ) (fun a : ℕ => a ^ 4) Nat.cast :=
  ⟨fun h => Nat.cast_injective h, fun m => (Nat.cast_pow m 4).symm⟩

theorem well_defined : Unary.WellDefined (fun a => a ^ 4 : ℚ → ℚ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 4 : ℚ → ℚ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 4 : ℚ → ℚ) := ⟨0, by simp⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ 4 : ℚ → ℚ) :=
  UnaryPart.identity part unary.nat.fourth_power.identity

theorem constant : ¬ Unary.Constant (fun a => a ^ 4 : ℚ → ℚ) :=
  UnaryPart.constant part unary.nat.fourth_power.constant

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 4 : ℚ → ℚ) :=
  UnaryPart.involutive part unary.nat.fourth_power.involutive

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 4 : ℚ → ℚ) :=
  UnaryPart.idempotent part unary.nat.fourth_power.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 4 : ℚ → ℚ) :=
  UnaryPart.unipotent part unary.nat.fourth_power.unipotent

theorem potent : ¬ Unary.Potent (fun a => a ^ 4 : ℚ → ℚ) :=
  UnaryPart.potent part unary.nat.fourth_power.potent

theorem additive : ¬ Unary.Additive (fun a => a ^ 4 : ℚ → ℚ) :=
  UnaryPart.additive part Nat.cast_add unary.nat.fourth_power.additive

theorem multiplicative : Unary.Multiplicative (fun a => a ^ 4 : ℚ → ℚ) := fun a b => mul_pow a b 4

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 4 : ℚ → ℚ) := fun ⟨p, n, h⟩ => n <| by
  have h : (0 + p) ^ 4 = 0 ^ 4 := h 0
  rw [zero_add, zero_pow (by decide)] at h; exact pow_eq_zero_iff (by decide) |>.mp h

theorem even : Unary.Even (fun a => a ^ 4 : ℚ → ℚ) := fun a => (by decide : Even 4).neg_pow a

theorem odd : ¬ Unary.Odd (fun a => a ^ 4 : ℚ → ℚ) := fun h => absurd (h 1) (by norm_num)

theorem injective : ¬ Unary.Injective (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => h 1 (-1) (by norm_num) (by norm_num)

theorem increasing : ¬ Unary.Increasing (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => absurd (h (-1) 0 (by norm_num)) (by norm_num)

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => absurd (h (-1) 0 (by norm_num)) (by norm_num)

theorem decreasing : ¬ Unary.Decreasing (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem subadditive : ¬ Unary.Subadditive (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem analytic : Unary.Analytic (fun a => a ^ 4 : ℚ → ℚ) := fun _ => analyticAt_id.pow 4

theorem convex : Unary.Convex (fun a => a ^ 4 : ℚ → ℚ) := fun a b t ⟨h, k⟩ => by
  simpa only [smul_eq_mul] using ((by decide : Even 4).convexOn_pow (𝕜 := ℚ)).2
    (Set.mem_univ a) (Set.mem_univ b) h (sub_nonneg.mpr k) (add_sub_cancel t 1)

theorem surjective : ¬ Unary.Surjective (fun a => a ^ 4 : ℚ → ℚ) := fun h => by
  obtain ⟨x, h⟩ := h 2
  exact NumberPowers.not_two_rat (n := 4) (by decide) x h

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 4 : ℚ → ℚ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic (fun a => a ^ 4 : ℚ → ℚ) :=
  Orbits.powers (K := ℚ) (by norm_num)

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 4 : ℚ → ℚ) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem extensive : ¬ Unary.Extensive (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => absurd (h (1 / 2)) (by norm_num)

theorem superadditive : ¬ Unary.Superadditive (fun a => a ^ 4 : ℚ → ℚ) :=
  fun h => absurd (h 1 (-1)) (by norm_num)

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous (fun a => a ^ 4 : ℚ → ℚ) :=
  RationalSlopes.power (k := 4) (by decide)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ 4 : ℚ → ℚ) :=
  FarAway.continuous (by fun_prop)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ 4 : ℚ → ℚ) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n) (fun n => n ^ 4) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 4) (by norm_num))
    (FarAway.flees_on FarAway.rat (fun n => -n) (fun n => (-n) ^ 4) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ 4 : ℚ → ℚ) :=
  FarAway.total_o (FarAway.not_oblique_rat
    (FarAway.fast_on FarAway.rat FarAway.rat_top (fun n => n) (fun n => n ^ 4) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num))
    (FarAway.fast_on FarAway.rat FarAway.rat_bot (fun n => -n) (fun n => (-n) ^ 4) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num)))

end unary.rat.fourth_power
