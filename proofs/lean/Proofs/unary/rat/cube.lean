import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Rat
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.NumberPowers
import Odbas.RationalSlopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.nat.cube

/-! (ℚ, …³) -/

namespace unary.rat.cube
open Odbas

private theorem part : UnaryPart.Of (fun a => a ^ 3 : ℚ → ℚ) (fun a : ℕ => a ^ 3) Nat.cast :=
  ⟨fun h => Nat.cast_injective h, fun m => (Nat.cast_pow m 3).symm⟩

theorem well_defined : Unary.WellDefined (fun a => a ^ 3 : ℚ → ℚ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 3 : ℚ → ℚ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 3 : ℚ → ℚ) := ⟨0, by simp⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ 3 : ℚ → ℚ) :=
  UnaryPart.identity part unary.nat.cube.identity

theorem constant : ¬ Unary.Constant (fun a => a ^ 3 : ℚ → ℚ) :=
  UnaryPart.constant part unary.nat.cube.constant

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 3 : ℚ → ℚ) :=
  UnaryPart.involutive part unary.nat.cube.involutive

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 3 : ℚ → ℚ) :=
  UnaryPart.idempotent part unary.nat.cube.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 3 : ℚ → ℚ) :=
  UnaryPart.unipotent part unary.nat.cube.unipotent

theorem potent : ¬ Unary.Potent (fun a => a ^ 3 : ℚ → ℚ) :=
  UnaryPart.potent part unary.nat.cube.potent

theorem additive : ¬ Unary.Additive (fun a => a ^ 3 : ℚ → ℚ) :=
  UnaryPart.additive part Nat.cast_add unary.nat.cube.additive

theorem multiplicative : Unary.Multiplicative (fun a => a ^ 3 : ℚ → ℚ) := fun a b => mul_pow a b 3

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 3 : ℚ → ℚ) := fun ⟨p, n, h⟩ => n <| by
  have h : (0 + p) ^ 3 = 0 ^ 3 := h 0
  rw [zero_add, zero_pow (by decide)] at h; exact pow_eq_zero_iff (by decide) |>.mp h

theorem odd : Unary.Odd (fun a => a ^ 3 : ℚ → ℚ) := fun a => (by decide : Odd 3).neg_pow a

theorem even : ¬ Unary.Even (fun a => a ^ 3 : ℚ → ℚ) := fun h => absurd (h 1) (by norm_num)

theorem injective : Unary.Injective (fun a => a ^ 3 : ℚ → ℚ) :=
  fun _ _ n h => n ((by decide : Odd 3).strictMono_pow.injective h)

theorem increasing : Unary.Increasing (fun a => a ^ 3 : ℚ → ℚ) :=
  fun _ _ h => (by decide : Odd 3).strictMono_pow.monotone h

theorem strictly_increasing : Unary.StrictlyIncreasing (fun a => a ^ 3 : ℚ → ℚ) :=
  fun _ _ h => (by decide : Odd 3).strictMono_pow h

theorem decreasing : ¬ Unary.Decreasing (fun a => a ^ 3 : ℚ → ℚ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => a ^ 3 : ℚ → ℚ) :=
  fun h => absurd (h 0 1 (by norm_num)) (by norm_num)

theorem subadditive : ¬ Unary.Subadditive (fun a => a ^ 3 : ℚ → ℚ) :=
  fun h => absurd (h 1 1) (by norm_num)

theorem analytic : Unary.Analytic (fun a => a ^ 3 : ℚ → ℚ) := fun _ => analyticAt_id.pow 3

theorem convex : ¬ Unary.Convex (fun a => a ^ 3 : ℚ → ℚ) :=
  fun h => absurd (h (-2) 0 (1 / 2) (by norm_num)) (by norm_num)

theorem surjective : ¬ Unary.Surjective (fun a => a ^ 3 : ℚ → ℚ) := fun h => by
  obtain ⟨x, h⟩ := h 2
  exact NumberPowers.not_two_rat (n := 3) (by decide) x h

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 3 : ℚ → ℚ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 3 : ℚ → ℚ) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem bounded : ¬ Unary.Bounded (fun a => a ^ 3 : ℚ → ℚ) :=
  Bounds.not_bounded fun n => ⟨((⌈n⌉₊ + 1 : ℕ) : ℚ), by
    have l : n < ((⌈n⌉₊ + 1 : ℕ) : ℚ) := (Nat.le_ceil n).trans_lt (by push_cast; linarith)
    have o : (1 : ℚ) ≤ ((⌈n⌉₊ + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    exact l.trans_le (le_self_pow₀ o (by norm_num))⟩

theorem isometry : ¬ Unary.Isometry (fun a => a ^ 3 : ℚ → ℚ) :=
  Steepness.not_isometry 0 2 (by norm_num [Rat.dist_eq])

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous (fun a => a ^ 3 : ℚ → ℚ) :=
  RationalSlopes.power (k := 3) (by decide)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ 3 : ℚ → ℚ) :=
  FarAway.continuous (by fun_prop)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ 3 : ℚ → ℚ) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n) (fun n => n ^ 3) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))
    (FarAway.flees_on FarAway.rat (fun n => -n) (fun n => (-n) ^ 3) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 3) (by norm_num)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ 3 : ℚ → ℚ) :=
  FarAway.total_o (FarAway.not_oblique_rat
    (FarAway.fast_on FarAway.rat FarAway.rat_top (fun n => n) (fun n => n ^ 3) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num))
    (FarAway.fast_on FarAway.rat FarAway.rat_bot (fun n => -n) (fun n => (-n) ^ 3) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Rat.cast_neg, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num)))

end unary.rat.cube
