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
import Odbas.Twice

/-! (ℕ, log₁₀) -/

namespace unary.nat.log10
open Odbas

private theorem e : Exponential (fun x a : ℕ => 10 ^ x = a) 10 := Exponential.nat (by norm_num)

theorem well_defined : PartialUnary.WellDefined (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.wellDefined e

theorem anti_identity : PartialUnary.AntiIdentity (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.antiIdentity e

theorem injective : PartialUnary.Injective (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.injective e

theorem increasing : PartialUnary.Increasing (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.increasing e

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.strictlyIncreasing e

theorem identity : ¬ PartialUnary.Identity (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_identity e

theorem has_fixed_point : ¬ PartialUnary.HasFixedPoint (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_hasFixedPoint e

theorem involutive : ¬ PartialUnary.Involutive (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_involutive e

theorem constant : ¬ PartialUnary.Constant (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_constant e

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_idempotent e

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_unipotent e

theorem potent : ¬ PartialUnary.Potent (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_potent e

theorem surjective : PartialUnary.Surjective (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  fun b => ⟨_, rfl⟩

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_decreasing e

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_strictlyDecreasing e

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_periodic e

theorem additive : ¬ PartialUnary.Additive (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_additive e

theorem multiplicative : ¬ PartialUnary.Multiplicative (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_multiplicative e

theorem subadditive : ¬ PartialUnary.Subadditive (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_subadditive e

theorem closed : ¬ PartialUnary.Closed (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Exponential.Log.not_closed e

theorem continuous : PartialUnary.Continuous (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  ExactRoots.continuous_of_discrete (Exponential.Log.wellDefined e)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic : PartialUnary.EventuallyPeriodic (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Orbits.log_ends_part (Nat.cast : ℕ → ℝ) well_defined Orbits.log_ten_range.1 Orbits.log_ten_range.2
    fun x y h => by
      have e : (x : ℝ) = 10 ^ y := by exact_mod_cast h.symm
      rw [e]; exact ⟨by positivity, Real.log_pow _ _⟩

theorem exponential : ¬ PartialUnary.Exponential (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  fun h => absurd (h 1 1 0 0 (by norm_num) (by norm_num)) (by norm_num)

theorem logarithmic : PartialUnary.Logarithmic (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  fun a b x y h k => by rw [← h, ← k]; exact pow_add _ x y

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  fun h => absurd (h 1 0 (by decide)) (by decide)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  fun h => by
  -- 1 + 1 is not a power of 10
  obtain ⟨v, k, _⟩ := h 1 1 0 0 (by decide) (by decide)
  have k : 10 ^ v = 2 := k
  have := Nat.lt_pow_self (n := v) (show 1 < 10 by decide)
  have : v < 2 := by omega
  interval_cases v <;> omega

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Bounds.of_surjective_part surjective

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 0) (by decide) (b := 10) (y := 1) (by decide) (by norm_num [Nat.dist_eq])

theorem lipschitz : PartialUnary.Lipschitz (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  Jumps.contracting fun a b x y h k l => by subst h k; exact Jumps.exp_step (by decide) l

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => 10 ^ (2 * n)) (fun n => 2 * n) (FarAway.up fun n => (Nat.le_mul_of_pos_left n two_pos).trans (Nat.lt_pow_self (by norm_num)).le) (fun n => rfl) fun n => by rw [Real.norm_natCast]; exact_mod_cast (Nat.le_mul_of_pos_left n two_pos))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 10 ^ b = a : ℕ → ℕ → Prop) :=
  FarAway.not_oblique_nat (FarAway.slow_on FarAway.nat FarAway.nat_top (fun n => 10 ^ (2 * n)) (fun n => 2 * n) (FarAway.up fun n => (Nat.le_mul_of_pos_left n two_pos).trans (Nat.lt_pow_self (by norm_num)).le) (fun n => rfl) fun n => by rw [Real.norm_natCast, Real.norm_natCast]; exact_mod_cast FarAway.exp10_big n)

end unary.nat.log10
