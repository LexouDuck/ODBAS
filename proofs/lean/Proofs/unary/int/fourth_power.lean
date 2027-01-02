import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Odbas.Analysis
import Odbas.Bounds
import Odbas.ComplexOrbits
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NumberPowers
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.nat.fourth_power

/-! (ℤ, …⁴) -/

namespace unary.int.fourth_power
open Odbas

private theorem part : UnaryPart.Of (fun a => a ^ 4 : ℤ → ℤ) (fun a : ℕ => a ^ 4) Nat.cast :=
  ⟨fun h => Nat.cast_injective h, fun m => (Nat.cast_pow m 4).symm⟩

theorem well_defined : Unary.WellDefined (fun a => a ^ 4 : ℤ → ℤ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 4 : ℤ → ℤ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 4 : ℤ → ℤ) := ⟨0, by simp⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ 4 : ℤ → ℤ) :=
  UnaryPart.identity part unary.nat.fourth_power.identity

theorem constant : ¬ Unary.Constant (fun a => a ^ 4 : ℤ → ℤ) :=
  UnaryPart.constant part unary.nat.fourth_power.constant

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 4 : ℤ → ℤ) :=
  UnaryPart.involutive part unary.nat.fourth_power.involutive

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 4 : ℤ → ℤ) :=
  UnaryPart.idempotent part unary.nat.fourth_power.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 4 : ℤ → ℤ) :=
  UnaryPart.unipotent part unary.nat.fourth_power.unipotent

theorem potent : ¬ Unary.Potent (fun a => a ^ 4 : ℤ → ℤ) :=
  UnaryPart.potent part unary.nat.fourth_power.potent

theorem additive : ¬ Unary.Additive (fun a => a ^ 4 : ℤ → ℤ) :=
  UnaryPart.additive part Nat.cast_add unary.nat.fourth_power.additive

theorem multiplicative : Unary.Multiplicative (fun a => a ^ 4 : ℤ → ℤ) := fun a b => mul_pow a b 4

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 4 : ℤ → ℤ) := fun ⟨p, n, h⟩ => n <| by
  have h : (0 + p) ^ 4 = 0 ^ 4 := h 0
  rw [zero_add, zero_pow (by decide)] at h; exact pow_eq_zero_iff (by decide) |>.mp h

theorem even : Unary.Even (fun a => a ^ 4 : ℤ → ℤ) := fun a => (by decide : Even 4).neg_pow a

theorem odd : ¬ Unary.Odd (fun a => a ^ 4 : ℤ → ℤ) := fun h => absurd (h 1) (by decide)

theorem injective : ¬ Unary.Injective (fun a => a ^ 4 : ℤ → ℤ) :=
  fun h => h 1 (-1) (by decide) (by decide)

theorem increasing : ¬ Unary.Increasing (fun a => a ^ 4 : ℤ → ℤ) :=
  fun h => absurd (h (-1) 0 (by decide)) (by decide)

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing (fun a => a ^ 4 : ℤ → ℤ) :=
  fun h => absurd (h (-1) 0 (by decide)) (by decide)

theorem decreasing : ¬ Unary.Decreasing (fun a => a ^ 4 : ℤ → ℤ) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => a ^ 4 : ℤ → ℤ) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem subadditive : ¬ Unary.Subadditive (fun a => a ^ 4 : ℤ → ℤ) :=
  fun h => absurd (h 1 1) (by decide)

theorem continuous : Unary.Continuous (fun a => a ^ 4 : ℤ → ℤ) := continuous_of_discreteTopology

theorem surjective : ¬ Unary.Surjective (fun a => a ^ 4 : ℤ → ℤ) := fun h => by
  obtain ⟨x, h⟩ := h 2
  exact NumberPowers.not_two_int (n := 4) (by decide) x h

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 4 : ℤ → ℤ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic (fun a => a ^ 4 : ℤ → ℤ) :=
  Orbits.powers (K := ℤ) (by norm_num)

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 4 : ℤ → ℤ) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem extensive : Unary.Extensive (fun a => a ^ 4 : ℤ → ℤ) :=
  fun a => (Int.le_self_sq a).trans ((Int.le_self_sq _).trans (by show (a ^ 2) ^ 2 ≤ a ^ 4; rw [← pow_mul]))

theorem superadditive : ¬ Unary.Superadditive (fun a => a ^ 4 : ℤ → ℤ) :=
  fun h => absurd (h 1 (-1)) (by decide)

theorem bounded : ¬ Unary.Bounded (fun a => a ^ 4 : ℤ → ℤ) :=
  Bounds.of_extensive extensive

theorem lipschitz : ¬ Unary.Lipschitz (fun a => a ^ 4 : ℤ → ℤ) :=
  Steepness.faster (fun n => n + 1) (fun _ => 0) fun n => by
    have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have l := pow_le_pow_right₀ (show (1 : ℝ) ≤ n + 1 by linarith) (show 2 ≤ 4 by decide)
    have e : |(n : ℝ) + 1| = n + 1 := abs_of_pos (by positivity)
    rw [Int.dist_eq, Int.dist_eq]; push_cast
    norm_num
    rw [e]; nlinarith

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ 4 : ℤ → ℤ) :=
  FarAway.discrete_total

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ 4 : ℤ → ℤ) :=
  FarAway.total_h (FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => n) (fun n => n ^ 4) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 4) (by norm_num))
    (FarAway.flees_on FarAway.int (fun n => -n) (fun n => (-n) ^ 4) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ 4 : ℤ → ℤ) :=
  FarAway.total_o (FarAway.not_oblique_int
    (FarAway.fast_on FarAway.int FarAway.int_top (fun n => n) (fun n => n ^ 4) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num))
    (FarAway.fast_on FarAway.int FarAway.int_bot (fun n => -n) (fun n => (-n) ^ 4) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num)))

end unary.int.fourth_power
