import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.Domains
import Odbas.ExactRoots
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NearMisses
import Odbas.Orbits
import Odbas.Steepness
import Odbas.Twice

/-! (ℕ, p_{…}) -/

namespace unary.nat.nth_prime
open Odbas Odbas.Domains

private theorem one : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) 1 2 := ⟨by decide, Nat.nth_prime_zero_eq_two⟩
private theorem two : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) 2 3 := ⟨by decide, Nat.nth_prime_one_eq_three⟩
private theorem four : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) 4 7 := ⟨by decide, Nat.nth_prime_three_eq_seven⟩
private theorem no : ¬ (0 : ℕ) ≠ 0 := by decide
private theorem same {a x y : ℕ} (h : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) a x)
    (k : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) a y) : x = y := h.2.symm.trans k.2
private theorem above {a x : ℕ} (h : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) a x) : a < x := by
  have := Nat.add_two_le_nth_prime (a - 1); have := h.2; omega
private theorem climbs {a b x y : ℕ} (h : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) a x)
    (k : (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) b y) (l : a < b) : x < y := by
  rw [← h.2, ← k.2]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by have := h.1; omega)
private theorem injective' : PartialUnary.Injective (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) := fun a b x h k => by
  rcases lt_trichotomy a b with l | l | l
  · exact absurd (climbs h k l) (lt_irrefl _)
  · exact l
  · exact absurd (climbs k h l) (lt_irrefl _)

theorem well_defined :
    PartialUnary.WellDefined (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_closed no

theorem closed_except :
    PartialUnary.Except.Closed (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) 0 :=
  fun _ h => ⟨_, h, rfl⟩

theorem identity :
    ¬ PartialUnary.Identity (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_identity no

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_involutive no

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun a h => (above h).false

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun ⟨a, h⟩ => (above h).false

theorem constant :
    ¬ PartialUnary.Constant (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_constant one (b := 0) fun h => no h.1

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_idempotent one fun h => absurd (same h two) (by decide)

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_unipotent one two no

theorem potent :
    ¬ PartialUnary.Potent (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_potent_of_injective injective' one fun y h => by have := above h; exact h.1 (by omega)

theorem injective :
    PartialUnary.Injective (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  injective'

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun h => by obtain ⟨y, h⟩ := h 0; exact absurd (above h) (by omega)

theorem increasing :
    PartialUnary.Increasing (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun a b x y h k l => by
  rcases l.eq_or_lt with rfl | l
  · exact (same h k).le
  · exact (climbs h k l).le

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun _ _ _ _ => climbs

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_decreasing one two (by decide) (by decide)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_strictlyDecreasing one two (by decide) (by decide)

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun ⟨p, n, h⟩ => n (by
  have := injective' _ _ _ ((h 1 2).mp one) one; omega)

theorem additive :
    ¬ PartialUnary.Additive (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_additive one one fun h => absurd (same h two) (by decide)

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  not_multiplicative one one fun h => absurd (same h one) (by decide)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun h => by
  -- the second is 3, and the fourth is 7
  obtain ⟨v, k, l⟩ := h 2 2 3 3 two two
  rw [same k four] at l; exact absurd l (by decide)

theorem continuous :
    PartialUnary.Continuous (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  ExactRoots.continuous_of_discrete wellDefined

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  Orbits.partial_rising well_defined (fun a => a ≠ 0) id (a := 1) one_ne_zero fun a h =>
    have h : a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = _ := ⟨h, rfl⟩
    ⟨_, h, (Nat.zero_lt_of_lt (above h)).ne', above h⟩

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun h => by
    -- 2 and 2 have the product 4, which is not prime
    have p : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have := (h 1 1 2 2 ⟨one_ne_zero, p⟩ ⟨one_ne_zero, p⟩).2
    exact absurd (this ▸ Nat.prime_nth_prime _) (by decide)

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun h => by
    have p : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have := (h 1 1 2 2 ⟨one_ne_zero, p⟩ ⟨one_ne_zero, p⟩).2.symm.trans p
    exact absurd this (by decide)

theorem extensive :
    PartialUnary.Extensive (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun a b ⟨a0, e⟩ => by
  have := Nat.add_two_le_nth_prime (a - 1)
  omega

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  fun h => by
  -- 3 and 3 are the second prime number twice, and the fourth one is 7; but 2 and 2 are the first one, and the second one is 3
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 1 2 2 ⟨one_ne_zero, Nat.nth_prime_zero_eq_two⟩ ⟨one_ne_zero, Nat.nth_prime_zero_eq_two⟩
  have k : Nat.nth Nat.Prime 1 = v := k
  rw [Nat.nth_prime_one_eq_three] at k; omega

theorem bounded :
    ¬ PartialUnary.Bounded (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨n + 1, _, ⟨n.succ_ne_zero, rfl⟩, extensive (n + 1) _ ⟨n.succ_ne_zero, rfl⟩⟩

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  Steepness.not_isometry_part ⟨two_ne_zero, Nat.nth_prime_one_eq_three⟩ ⟨three_ne_zero, Nat.nth_prime_two_eq_five⟩ (by norm_num [Nat.dist_eq])

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  Jumps.nth_prime

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n + 1) (fun n => Nat.nth Nat.Prime n)
    (FarAway.up fun n => n.le_succ) (fun n => ⟨n.succ_ne_zero, rfl⟩)
    fun n => by rw [Real.norm_natCast]; exact_mod_cast n.le_succ.trans ((Nat.le_succ _).trans (Nat.add_two_le_nth_prime n)))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => a ≠ 0 ∧ Nat.nth Nat.Prime (a - 1) = b : ℕ → ℕ → Prop) :=
  FarAway.not_oblique_nat fun m n m0 ⟨_, t⟩ => by
  -- if the primes were m·a + n after some point, then after p, there would be p + p·m, which is not a prime
  obtain ⟨N, h⟩ := Filter.eventually_atTop.mp (t 1 one_pos)
  have at_ a (ha : N ≤ a) : Nat.nth Nat.Prime a = m * (a + 1) + n := by
    have := h (a + 1) (by omega) _ ⟨a.succ_ne_zero, rfl⟩
    by_contra ne; exact absurd (Nat.pairwise_one_le_dist ne) (not_le.mpr this)
  have p := Nat.prime_nth_prime N
  have q := Nat.prime_nth_prime (N + Nat.nth Nat.Prime N)
  have e : Nat.nth Nat.Prime (N + Nat.nth Nat.Prime N) = Nat.nth Nat.Prime N * (m + 1) := by
    rw [at_ _ (Nat.le_add_right _ _)]; nth_rw 2 [at_ N le_rfl]; rw [at_ N le_rfl]; ring
  exact Nat.not_prime_mul p.ne_one (by omega) (e ▸ q)

end unary.nat.nth_prime
