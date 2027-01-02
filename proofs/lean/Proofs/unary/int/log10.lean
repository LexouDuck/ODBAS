import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.ExactRoots
import Odbas.Exponentials
import Odbas.FarAway
import Odbas.Jumps
import Odbas.RealOrbits
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℤ, log₁₀) -/

namespace unary.int.log10
open Odbas

private theorem e : Exponential (fun x a : ℤ => 0 ≤ x ∧ 10 ^ x.natAbs = a) 10 := Exponential.int (by norm_num)

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.wellDefined e

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.antiIdentity e

theorem injective : PartialUnary.Injective (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.injective e

theorem increasing :
    PartialUnary.Increasing (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.increasing e

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.strictlyIncreasing e

theorem identity : ¬ PartialUnary.Identity (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_identity e

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_hasFixedPoint e

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_involutive e

theorem constant : ¬ PartialUnary.Constant (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_constant e

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_idempotent e

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_unipotent e

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_potent e

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  fun h => by obtain ⟨_, h, _⟩ := h (-1); omega

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_decreasing e

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_strictlyDecreasing e

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_periodic e

theorem additive : ¬ PartialUnary.Additive (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_additive e

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_multiplicative e

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_subadditive e

theorem even : ¬ PartialUnary.Even (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_even e

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_odd e

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Exponential.Log.not_closed e

theorem continuous :
    PartialUnary.Continuous (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  ExactRoots.continuous_of_discrete (Exponential.Log.wellDefined e)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Orbits.log_ends_part (Int.cast : ℤ → ℝ) well_defined Orbits.log_ten_range.1 Orbits.log_ten_range.2
    fun x y ⟨p, h⟩ => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le p
      have e : (x : ℝ) = 10 ^ n := by exact_mod_cast h.symm
      rw [e]; exact ⟨by positivity, by simp [Real.log_pow]⟩

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  SumsProducts.partial_exponential (a := 1) (b := 1) (x := 0) (y := 0) (by norm_num) (by norm_num) (by norm_num)

theorem logarithmic : PartialUnary.Logarithmic (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  fun a b x y ⟨p, h⟩ ⟨q, k⟩ => ⟨add_nonneg p q, by rw [← h, ← k, Int.natAbs_add_of_nonneg p q, pow_add]⟩

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  fun h => absurd (h 1 0 (by decide)) (by decide)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  fun h => by
  -- 1 + 1 is not a power of 10
  obtain ⟨v, ⟨_, k⟩, _⟩ := h 1 1 0 0 (by decide) (by decide)
  have k : (10 : Int) ^ v.natAbs = 2 := k
  have k : 10 ^ v.natAbs = 2 := by exact_mod_cast k
  have := Nat.lt_pow_self (n := v.natAbs) (show 1 < 10 by decide)
  have : v.natAbs < 2 := by omega
  interval_cases v.natAbs <;> omega

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨10 ^ (n.natAbs + 1), n.natAbs + 1, ⟨by omega, by congr 1⟩, by omega⟩

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 0) (by decide) (b := 10) (y := 1) (by decide) (by norm_num [Int.dist_eq])

theorem lipschitz : PartialUnary.Lipschitz (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  Jumps.contracting_int fun a b x y h k l => by
    obtain ⟨x0, rfl⟩ := h; obtain ⟨y0, rfl⟩ := k
    lift x to ℕ using x0; lift y to ℕ using y0
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact_mod_cast Jumps.exp_step (b := 10) (by decide) (by exact_mod_cast l)

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => 10 ^ (2 * n)) (fun n => 2 * n) (FarAway.up fun n => by exact_mod_cast (Nat.le_mul_of_pos_left n two_pos).trans (Nat.lt_pow_self (a := 10) (by norm_num)).le) (fun n => ⟨by positivity, by simp [Int.natAbs_mul]⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast (Nat.le_mul_of_pos_left n two_pos))
    (FarAway.nothing ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have : 0 ≤ a := e.2 ▸ by positivity
      omega))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 ≤ b ∧ 10 ^ b.natAbs = a : ℤ → ℤ → Prop) :=
  FarAway.not_oblique_int
    (FarAway.slow_on FarAway.int FarAway.int_top (fun n => 10 ^ (2 * n)) (fun n => 2 * n) (FarAway.up fun n => by exact_mod_cast (Nat.le_mul_of_pos_left n two_pos).trans (Nat.lt_pow_self (a := 10) (by norm_num)).le) (fun n => ⟨by positivity, by simp [Int.natAbs_mul]⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.exp10_big n)
    (FarAway.nothing_slant ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have : 0 ≤ a := e.2 ▸ by positivity
      omega))

end unary.int.log10
