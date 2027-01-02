import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NumberPowers
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice
import Odbas.UnaryPart
import Proofs.unary.nat.cube

/-! (ℤ, …³) -/

namespace unary.int.cube
open Odbas

private theorem part : UnaryPart.Of (fun a => a ^ 3 : ℤ → ℤ) (fun a : ℕ => a ^ 3) Nat.cast :=
  ⟨fun h => Nat.cast_injective h, fun m => (Nat.cast_pow m 3).symm⟩

theorem well_defined : Unary.WellDefined (fun a => a ^ 3 : ℤ → ℤ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 3 : ℤ → ℤ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 3 : ℤ → ℤ) := ⟨0, by simp⟩

theorem identity : ¬ Unary.Identity (fun a => a ^ 3 : ℤ → ℤ) :=
  UnaryPart.identity part unary.nat.cube.identity

theorem constant : ¬ Unary.Constant (fun a => a ^ 3 : ℤ → ℤ) :=
  UnaryPart.constant part unary.nat.cube.constant

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 3 : ℤ → ℤ) :=
  UnaryPart.involutive part unary.nat.cube.involutive

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 3 : ℤ → ℤ) :=
  UnaryPart.idempotent part unary.nat.cube.idempotent

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 3 : ℤ → ℤ) :=
  UnaryPart.unipotent part unary.nat.cube.unipotent

theorem potent : ¬ Unary.Potent (fun a => a ^ 3 : ℤ → ℤ) :=
  UnaryPart.potent part unary.nat.cube.potent

theorem additive : ¬ Unary.Additive (fun a => a ^ 3 : ℤ → ℤ) :=
  UnaryPart.additive part Nat.cast_add unary.nat.cube.additive

theorem multiplicative : Unary.Multiplicative (fun a => a ^ 3 : ℤ → ℤ) := fun a b => mul_pow a b 3

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 3 : ℤ → ℤ) := fun ⟨p, n, h⟩ => n <| by
  have h : (0 + p) ^ 3 = 0 ^ 3 := h 0
  rw [zero_add, zero_pow (by decide)] at h; exact pow_eq_zero_iff (by decide) |>.mp h

theorem odd : Unary.Odd (fun a => a ^ 3 : ℤ → ℤ) := fun a => (by decide : Odd 3).neg_pow a

theorem even : ¬ Unary.Even (fun a => a ^ 3 : ℤ → ℤ) := fun h => absurd (h 1) (by decide)

theorem injective : Unary.Injective (fun a => a ^ 3 : ℤ → ℤ) :=
  fun _ _ n h => n ((by decide : Odd 3).strictMono_pow.injective h)

theorem increasing : Unary.Increasing (fun a => a ^ 3 : ℤ → ℤ) :=
  fun _ _ h => (by decide : Odd 3).strictMono_pow.monotone h

theorem strictly_increasing : Unary.StrictlyIncreasing (fun a => a ^ 3 : ℤ → ℤ) :=
  fun _ _ h => (by decide : Odd 3).strictMono_pow h

theorem decreasing : ¬ Unary.Decreasing (fun a => a ^ 3 : ℤ → ℤ) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => a ^ 3 : ℤ → ℤ) :=
  fun h => absurd (h 0 1 (by decide)) (by decide)

theorem subadditive : ¬ Unary.Subadditive (fun a => a ^ 3 : ℤ → ℤ) :=
  fun h => absurd (h 1 1) (by decide)

theorem continuous : Unary.Continuous (fun a => a ^ 3 : ℤ → ℤ) := continuous_of_discreteTopology

theorem surjective : ¬ Unary.Surjective (fun a => a ^ 3 : ℤ → ℤ) := fun h => by
  obtain ⟨x, h⟩ := h 2
  exact NumberPowers.not_two_int (n := 3) (by decide) x h

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 3 : ℤ → ℤ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 3 : ℤ → ℤ) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem bounded : ¬ Unary.Bounded (fun a => a ^ 3 : ℤ → ℤ) :=
  Bounds.not_bounded fun n => ⟨n.natAbs + 1, by show n < ((n.natAbs : Int) + 1) ^ 3; have : n ≤ n.natAbs := Int.le_natAbs; have p : (0 : Int) ≤ n.natAbs := Int.natCast_nonneg _; nlinarith [pow_nonneg p 3, pow_nonneg p 2]⟩

theorem isometry : ¬ Unary.Isometry (fun a => a ^ 3 : ℤ → ℤ) :=
  Steepness.not_isometry 0 2 (by norm_num [Int.dist_eq])

theorem lipschitz : ¬ Unary.Lipschitz (fun a => a ^ 3 : ℤ → ℤ) :=
  Steepness.faster (fun n => n + 1) (fun _ => 0) fun n => by
    have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have l := pow_le_pow_right₀ (show (1 : ℝ) ≤ n + 1 by linarith) (show 2 ≤ 3 by decide)
    have e : |(n : ℝ) + 1| = n + 1 := abs_of_pos (by positivity)
    rw [Int.dist_eq, Int.dist_eq]; push_cast
    norm_num
    rw [e]; nlinarith

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ 3 : ℤ → ℤ) :=
  FarAway.discrete_total

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ 3 : ℤ → ℤ) :=
  FarAway.total_h (FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => n) (fun n => n ^ 3) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))
    (FarAway.flees_on FarAway.int (fun n => -n) (fun n => (-n) ^ 3) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_up n (k := 3) (by norm_num)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ 3 : ℤ → ℤ) :=
  FarAway.total_o (FarAway.not_oblique_int
    (FarAway.fast_on FarAway.int FarAway.int_top (fun n => n) (fun n => n ^ 3) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num))
    (FarAway.fast_on FarAway.int FarAway.int_bot (fun n => -n) (fun n => (-n) ^ 3) (FarAway.down fun n => le_rfl) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num)))

end unary.int.cube
