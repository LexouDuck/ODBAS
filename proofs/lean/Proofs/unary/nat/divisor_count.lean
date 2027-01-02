import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Odbas.Bounds
import Odbas.Domains
import Odbas.ExactRoots
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NearMisses
import Odbas.Orbits
import Odbas.Steepness
import Odbas.Twice

/-! (ℕ, τ) -/

namespace unary.nat.divisor_count
open Odbas Odbas.Domains

private theorem one : (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) 1 1 := ⟨by decide, by decide⟩
private theorem two : (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) 2 2 := ⟨by decide, by decide⟩
private theorem four : (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) 4 3 := ⟨by decide, by decide⟩
private theorem no : ¬ (0 : ℕ) ≠ 0 := by decide

theorem well_defined :
    PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  wellDefined

theorem closed : ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_closed no

theorem closed_except :
    PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) 0 :=
  fun _ h => ⟨_, h, rfl⟩

theorem identity :
    ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_involutive no

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) := ⟨1, one⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_antiIdentity one

theorem constant :
    ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_constant one (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_idempotent four (by decide)

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_unipotent one one no

theorem potent : ¬ PartialUnary.Potent (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun h => by
  -- the values of 4 are 3, 2, 2, 2…
  obtain ⟨n, h⟩ := h 4
  have : ∀ n x, PartialUnary.Power (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) 4 (n + 2) x → x = 2 := fun n => by
    induction n with
    | zero =>
      rintro x ⟨y, ⟨z, rfl, _, rfl⟩, _, rfl⟩; decide
    | succ n ih =>
      rintro x ⟨y, h, _, rfl⟩; rw [ih y h]; decide
  exact absurd (this n 3 ((h 3).mpr four)) (by decide)

theorem injective :
    ¬ PartialUnary.Injective (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun h => absurd (h 2 3 2 two ⟨by decide, by decide⟩) (by decide)

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun h => by obtain ⟨x, n, h⟩ := h 0; exact n (Nat.divisors_eq_empty.mp (Finset.card_eq_zero.mp h))

theorem surjective_except :
    PartialUnary.Except.Surjective (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) 0 :=
  fun a h => ⟨2 ^ (a - 1), by positivity, by
  -- 1, 2, 4… 2^(a − 1)
  show (2 ^ (a - 1)).divisors.card = a
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]; omega⟩

theorem increasing :
    ¬ PartialUnary.Increasing (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_increasing four ⟨by decide, by decide⟩ (b := 5) (y := 2) (by decide) (by decide)

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_strictlyIncreasing four ⟨by decide, by decide⟩ (b := 5) (y := 2) (by decide) (by decide)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_decreasing one two (by decide) (by decide)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_strictlyDecreasing one two (by decide) (by decide)

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun ⟨p, n, h⟩ => no ((h 0 p.divisors.card).mpr ⟨by rwa [zero_add], by rw [zero_add]⟩).1

theorem additive :
    ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_additive two two (by decide)

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_multiplicative two two (by decide)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  not_subadditive (a := 1) (b := 5) one ⟨by decide, (by decide : _ = 2)⟩ (by decide)

theorem continuous :
    PartialUnary.Continuous (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  ExactRoots.continuous_of_discrete wellDefined

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  Twice.two 1 2 (one) (two) (by decide)

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  Orbits.periodic fun a => Orbits.falls well_defined (fun _ => True) id (fun a x _ h => by
    have : x ≤ a := h.2 ▸ Nat.card_divisors_le_self a
    exact this.eq_or_lt.imp_right fun l => ⟨trivial, l⟩) a trivial

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun h => absurd (h 1 1 1 1 one one) (by decide)

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun h => absurd (h 1 1 1 1 one one) (by decide)

theorem extensive : ¬ PartialUnary.Extensive (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun h => absurd (h 3 2 (by decide)) (by decide)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 2 1 2 1 (by decide) (by decide)
  have : v = 2 := k.2.symm
  omega

theorem bounded : ¬ PartialUnary.Bounded (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨2 ^ n, n + 1, ⟨pow_ne_zero n two_ne_zero, by rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]⟩, Nat.lt_succ_self n⟩

theorem isometry : ¬ PartialUnary.Isometry (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) (by decide) (b := 4) (y := 3) (by decide) (by norm_num [Nat.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  Jumps.divisor_count

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => 2 ^ n) (fun n => n + 1) (FarAway.up fun n => Nat.lt_two_pow_self.le)
    (fun n => ⟨by positivity, by rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]⟩)
    fun n => by rw [Real.norm_natCast]; exact_mod_cast n.le_succ)

private theorem primes (n : ℕ) : ∃ p, 2 * n + 2 ≤ p ∧ p.Prime := Nat.exists_infinite_primes _

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a ≠ 0 ∧ a.divisors.card = b : ℕ → ℕ → Prop) :=
  FarAway.not_oblique_nat (FarAway.slow_on FarAway.nat FarAway.nat_top (fun n => (primes n).choose) (fun _ => 2)
    (FarAway.up fun n => by have := (primes n).choose_spec.1; push_cast; omega)
    (fun n => ⟨(primes n).choose_spec.2.ne_zero, by rw [(primes n).choose_spec.2.divisors, Finset.card_pair (primes n).choose_spec.2.ne_one.symm]⟩)
    fun n => by rw [Real.norm_natCast, Real.norm_natCast]; have := (primes n).choose_spec.1; exact_mod_cast (by omega : n * 2 ≤ _))

end unary.nat.divisor_count
