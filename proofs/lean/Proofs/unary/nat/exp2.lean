import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.Bounds
import Odbas.Climbing
import Odbas.Exponentials
import Odbas.FarAway
import Odbas.Jumps
import Odbas.Steepness

/-! (ℕ, 2^{…}) -/

namespace unary.nat.exp2
open Odbas Odbas.Climbing

private theorem e : Exponential (fun a x : ℕ => 2 ^ a = x) 2 := Exponential.nat le_rfl
private theorem climbs : StrictMono (fun a => 2 ^ a : ℕ → ℕ) := fun _ _ => Nat.pow_lt_pow_right one_lt_two
private theorem above (a : ℕ) : a < 2 ^ a := Nat.lt_two_pow_self

theorem well_defined : Unary.WellDefined (fun a => 2 ^ a : ℕ → ℕ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => 2 ^ a : ℕ → ℕ) := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity (fun a => 2 ^ a : ℕ → ℕ) := fun h => (above 0).ne' (h 0)

theorem involutive : ¬ Unary.Involutive (fun a => 2 ^ a : ℕ → ℕ) :=
  not_involutive climbs (above 0).ne'

theorem idempotent : ¬ Unary.Idempotent (fun a => 2 ^ a : ℕ → ℕ) :=
  not_idempotent climbs (above 0).ne'

theorem potent : ¬ Unary.Potent (fun a => 2 ^ a : ℕ → ℕ) := not_potent climbs (above 0).ne'

theorem constant : ¬ Unary.Constant (fun a => 2 ^ a : ℕ → ℕ) := not_constant climbs zero_lt_one

theorem unipotent : ¬ Unary.Unipotent (fun a => 2 ^ a : ℕ → ℕ) := not_unipotent climbs zero_lt_one

theorem injective : Unary.Injective (fun a => 2 ^ a : ℕ → ℕ) := Climbing.injective climbs

theorem increasing : Unary.Increasing (fun a => 2 ^ a : ℕ → ℕ) := Climbing.increasing climbs

theorem strictly_increasing : Unary.StrictlyIncreasing (fun a => 2 ^ a : ℕ → ℕ) :=
  Climbing.strictlyIncreasing climbs

theorem decreasing : ¬ Unary.Decreasing (fun a => 2 ^ a : ℕ → ℕ) :=
  not_decreasing climbs zero_lt_one

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => 2 ^ a : ℕ → ℕ) :=
  not_strictlyDecreasing climbs zero_lt_one

theorem periodic : ¬ Unary.Periodic (fun a => 2 ^ a : ℕ → ℕ) :=
  fun ⟨p, n, h⟩ => e.not_periodic ⟨p, n, fun a x => by have := h a; dsimp only at this ⊢; rw [this]⟩

theorem anti_identity : Unary.AntiIdentity (fun a => 2 ^ a : ℕ → ℕ) := fun a => (above a).ne'

theorem surjective : ¬ Unary.Surjective (fun a => 2 ^ a : ℕ → ℕ) := e.not_surjective

theorem additive : ¬ Unary.Additive (fun a => 2 ^ a : ℕ → ℕ) :=
  fun h => e.not_additive (by rintro a b _ _ rfl rfl; exact h a b)

theorem multiplicative : ¬ Unary.Multiplicative (fun a => 2 ^ a : ℕ → ℕ) :=
  fun h => e.not_multiplicative (by rintro a b _ _ rfl rfl; exact h a b)

theorem subadditive : ¬ Unary.Subadditive (fun a => 2 ^ a : ℕ → ℕ) :=
  fun h => e.not_subadditive (by rintro a b _ _ rfl rfl; exact ⟨_, rfl, h a b⟩)

theorem has_fixed_point : ¬ Unary.HasFixedPoint (fun a => 2 ^ a : ℕ → ℕ) :=
  fun ⟨x, h⟩ => e.antiIdentity x h

theorem continuous : Unary.Continuous (fun a => 2 ^ a : ℕ → ℕ) := continuous_of_discreteTopology

theorem exponential : Unary.Exponential (fun a => 2 ^ a : ℕ → ℕ) :=
  fun a b => pow_add 2 a b

theorem extensive : Unary.Extensive (fun a => 2 ^ a : ℕ → ℕ) :=
  fun a => (Nat.lt_two_pow_self).le

theorem superadditive : ¬ Unary.Superadditive (fun a => 2 ^ a : ℕ → ℕ) :=
  fun h => absurd (h 0 0) (by decide)

theorem bounded : ¬ Unary.Bounded (fun a => 2 ^ a : ℕ → ℕ) :=
  Bounds.of_extensive extensive

theorem isometry : ¬ Unary.Isometry (fun a => 2 ^ a : ℕ → ℕ) :=
  Steepness.not_isometry 0 2 (by norm_num [Nat.dist_eq])

theorem lipschitz : ¬ Unary.Lipschitz (fun a => 2 ^ a : ℕ → ℕ) :=
  Jumps.exp2

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => 2 ^ a : ℕ → ℕ) :=
  FarAway.discrete_total

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => 2 ^ a : ℕ → ℕ) :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => 2 * n) (fun n => 2 ^ (2 * n)) (FarAway.up fun n => (Nat.le_mul_of_pos_left n two_pos)) (fun n => rfl) fun n => by rw [Real.norm_natCast]; exact_mod_cast (Nat.le_mul_of_pos_left n two_pos).trans Nat.lt_two_pow_self.le))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => 2 ^ a : ℕ → ℕ) :=
  FarAway.total_o (FarAway.not_oblique_nat (FarAway.fast_on FarAway.nat FarAway.nat_top (fun n => 2 * n) (fun n => 2 ^ (2 * n)) (FarAway.up fun n => (Nat.le_mul_of_pos_left n two_pos)) (fun n => rfl) fun n => by rw [Real.norm_natCast, Real.norm_natCast]; exact_mod_cast FarAway.exp2_big n))

end unary.nat.exp2
