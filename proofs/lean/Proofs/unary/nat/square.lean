import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Nat
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NumberPowers
import Odbas.Steepness
import Odbas.Twice

/-! (ℕ, …²) -/

namespace unary.nat.square
open Odbas

theorem well_defined : Unary.WellDefined (fun a => a ^ 2 : ℕ → ℕ) := fun _ _ h => by rw [h]

theorem closed : Unary.Closed (fun a => a ^ 2 : ℕ → ℕ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun a => a ^ 2 : ℕ → ℕ) := ⟨0, rfl⟩

theorem potent : ¬ Unary.Potent (fun a => a ^ 2 : ℕ → ℕ) := NumberPowers.not_potent (by decide)

theorem injective : Unary.Injective (fun a => a ^ 2 : ℕ → ℕ) :=
  fun _ _ n h => n (Nat.pow_left_injective (by decide) h)

theorem surjective : ¬ Unary.Surjective (fun a => a ^ 2 : ℕ → ℕ) := fun h => by
  obtain ⟨x, h⟩ := h 2
  exact NumberPowers.not_two (n := 2) (by decide) x h

theorem increasing : Unary.Increasing (fun a => a ^ 2 : ℕ → ℕ) :=
  fun _ _ h => Nat.pow_le_pow_left h 2

theorem strictly_increasing : Unary.StrictlyIncreasing (fun a => a ^ 2 : ℕ → ℕ) :=
  fun _ _ h => Nat.pow_lt_pow_left h (by decide)

theorem decreasing : ¬ Unary.Decreasing (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 0 1) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 0 1) (by decide)

theorem subadditive : ¬ Unary.Subadditive (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 1 1) (by decide)

theorem additive : ¬ Unary.Additive (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 1 1) (by decide)

theorem multiplicative : Unary.Multiplicative (fun a => a ^ 2 : ℕ → ℕ) := fun a b => mul_pow a b 2

theorem periodic : ¬ Unary.Periodic (fun a => a ^ 2 : ℕ → ℕ) :=
  fun ⟨p, n, h⟩ => n (Nat.eq_zero_of_add_eq_zero_left
    (Nat.pow_left_injective (by decide) (h 0)))

theorem continuous : Unary.Continuous (fun a => a ^ 2 : ℕ → ℕ) := continuous_of_discreteTopology

theorem identity : ¬ Unary.Identity (fun a => a ^ 2 : ℕ → ℕ) := fun h => absurd (h 2) (by decide)

theorem constant : ¬ Unary.Constant (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 0 1) (by decide)

theorem involutive : ¬ Unary.Involutive (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 2) (by decide)

theorem idempotent : ¬ Unary.Idempotent (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 2) (by decide)

theorem unipotent : ¬ Unary.Unipotent (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 0 1) (by decide)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun a => a ^ 2 : ℕ → ℕ) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun a => a ^ 2 : ℕ → ℕ) :=
  fun h => absurd (h 0 1) (by decide)

theorem extensive : Unary.Extensive (fun a => a ^ 2 : ℕ → ℕ) :=
  fun a => Nat.le_self_pow (n := 2) (by decide) a

theorem superadditive : Unary.Superadditive (fun a => a ^ 2 : ℕ → ℕ) :=
  fun a b => by
  show a ^ 2 + b ^ 2 ≤ (a + b) ^ 2
  have : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
  omega

theorem bounded : ¬ Unary.Bounded (fun a => a ^ 2 : ℕ → ℕ) :=
  Bounds.of_extensive extensive

theorem isometry : ¬ Unary.Isometry (fun a => a ^ 2 : ℕ → ℕ) :=
  Steepness.not_isometry 0 2 (by norm_num [Nat.dist_eq])

theorem lipschitz : ¬ Unary.Lipschitz (fun a => a ^ 2 : ℕ → ℕ) :=
  Jumps.neighbors id fun n => .inl (by show n ^ 2 + n + 1 ≤ (n + 1) ^ 2; ring_nf; nlinarith [sq_nonneg n, pow_pos (Nat.succ_pos n) 3, Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)])

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun a => a ^ 2 : ℕ → ℕ) :=
  FarAway.discrete_total

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun a => a ^ 2 : ℕ → ℕ) :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n) (fun n => n ^ 2) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by rw [Real.norm_natCast]; exact_mod_cast FarAway.power_up n (k := 2) (by norm_num)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun a => a ^ 2 : ℕ → ℕ) :=
  FarAway.total_o (FarAway.not_oblique_nat (FarAway.fast_on FarAway.nat FarAway.nat_top (fun n => n) (fun n => n ^ 2) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => by rw [Real.norm_natCast, Real.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 2) (by norm_num)))

end unary.nat.square
