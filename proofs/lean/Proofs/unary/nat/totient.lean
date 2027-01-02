import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Jumps
import Odbas.Orbits
import Odbas.Twice

/-! (ℕ, φ) -/

namespace unary.nat.totient
open Odbas

theorem well_defined : Unary.WellDefined Nat.totient := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Nat.totient := fun _ => ⟨_, rfl⟩

theorem continuous : Unary.Continuous Nat.totient := continuous_of_discreteTopology

theorem identity : ¬ Unary.Identity Nat.totient := fun h => absurd (h 3) (by decide)

theorem anti_identity : ¬ Unary.AntiIdentity Nat.totient := fun h => absurd (h 0) (by decide)

theorem constant : ¬ Unary.Constant Nat.totient := fun h => absurd (h 1 0) (by decide)

theorem involutive : ¬ Unary.Involutive Nat.totient := fun h => absurd (h 3) (by decide)

theorem idempotent : ¬ Unary.Idempotent Nat.totient := fun h => absurd (h 5) (by decide)

theorem unipotent : ¬ Unary.Unipotent Nat.totient := fun h => absurd (h 5 0) (by decide)

theorem injective : ¬ Unary.Injective Nat.totient := fun h => h 1 2 (by decide) (by decide)

theorem increasing : ¬ Unary.Increasing Nat.totient :=
  fun h => absurd (h 5 6 (by decide)) (by decide)

theorem decreasing : ¬ Unary.Decreasing Nat.totient :=
  fun h => absurd (h 2 3 (by decide)) (by decide)

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Nat.totient :=
  fun h => absurd (h 5 6 (by decide)) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Nat.totient :=
  fun h => absurd (h 2 3 (by decide)) (by decide)

theorem additive : ¬ Unary.Additive Nat.totient := fun h => absurd (h 1 1) (by decide)

theorem multiplicative : ¬ Unary.Multiplicative Nat.totient := fun h => absurd (h 2 2) (by decide)

theorem subadditive : ¬ Unary.Subadditive Nat.totient := fun h => absurd (h 2 3) (by decide)

theorem has_fixed_point : Unary.HasFixedPoint Nat.totient := ⟨0, rfl⟩

theorem surjective : ¬ Unary.Surjective Nat.totient := fun h => by
  -- above 2, all the results are even
  obtain ⟨n, h⟩ := h 3
  rcases le_or_gt n 2 with l | l
  · interval_cases n <;> exact absurd h (by decide)
  · have := Nat.totient_even l; rw [h] at this; exact absurd this (by decide)

theorem periodic : ¬ Unary.Periodic Nat.totient :=
  fun ⟨p, n, h⟩ => n (Nat.totient_eq_zero.mp (by have := h 0; rwa [zero_add] at this))

theorem potent : ¬ Unary.Potent Nat.totient := fun h => by
  -- the values of 5 are 4, 2, 1, 1, 1…
  have : ∀ n, Unary.power Nat.totient 5 (n + 2) ≤ 2 := fun n => by
    induction n with
    | zero => decide
    | succ n ih =>
      show Nat.totient (Unary.power Nat.totient 5 (n + 2)) ≤ 2
      generalize Unary.power Nat.totient 5 (n + 2) = x at ih ⊢
      interval_cases x <;> decide
  obtain ⟨n, h⟩ := h 5
  exact absurd (h ▸ this n) (by decide)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Nat.totient :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem eventually_periodic : Unary.EventuallyPeriodic Nat.totient :=
  Orbits.total_falls Nat.totient_le

theorem exponential : ¬ Unary.Exponential Nat.totient :=
  fun h => absurd (h 0 1) (by simp)

theorem extensive : ¬ Unary.Extensive Nat.totient :=
  fun h => absurd (h 2) (by decide)

theorem superadditive : ¬ Unary.Superadditive Nat.totient :=
  fun h => absurd (h 1 1) (by decide)

theorem bounded : ¬ Unary.Bounded Nat.totient :=
  Bounds.not_bounded fun n => by
    obtain ⟨p, l, h⟩ := Nat.exists_infinite_primes (n + 2)
    exact ⟨p, by rw [Nat.totient_prime h]; omega⟩

theorem lipschitz : ¬ Unary.Lipschitz Nat.totient :=
  Jumps.totient

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Nat.totient :=
  FarAway.discrete_total

private theorem primes (n : ℕ) : ∃ p, 2 * n + 2 ≤ p ∧ p.Prime := Nat.exists_infinite_primes _

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Nat.totient :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => (primes n).choose) (fun n => (primes n).choose - 1)
    (FarAway.up fun n => by have := (primes n).choose_spec.1; push_cast; omega) (fun n => Nat.totient_prime (primes n).choose_spec.2)
    fun n => by rw [Real.norm_natCast]; have := (primes n).choose_spec.1; exact_mod_cast (by omega : n ≤ _ - 1)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Nat.totient :=
  FarAway.total_o <| FarAway.not_oblique_nat <|
  FarAway.slopes_on FarAway.nat FarAway.nat_top 1 (1 / 2) (by norm_num) 1 (fun n => (primes n).choose) (fun n => (primes n).choose - 1)
    (fun n => 2 ^ (n + 1)) (fun n => 2 ^ n)
    (FarAway.up fun n => by have := (primes n).choose_spec.1; push_cast; omega)
    (FarAway.up fun n => by exact_mod_cast n.le_succ.trans Nat.lt_two_pow_self.le)
    (fun n => Nat.totient_prime (primes n).choose_spec.2) (fun n => by show Nat.totient _ = _; rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp)
    (fun n => by rw [Nat.cast_sub (primes n).choose_spec.2.one_le]; simp) fun n => by push_cast; rw [pow_succ]; ring_nf; simp

end unary.nat.totient
