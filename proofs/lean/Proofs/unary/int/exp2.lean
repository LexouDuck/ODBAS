import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Bounds
import Odbas.ExactRoots
import Odbas.Exponentials
import Odbas.FarAway
import Odbas.Jumps
import Odbas.Orbits
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℤ, 2^{…}) -/

namespace unary.int.exp2
open Odbas

private theorem e : Exponential (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) 2 := Exponential.int le_rfl

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) := e.wellDefined

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.antiIdentity

theorem injective : PartialUnary.Injective (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.injective

theorem increasing :
    PartialUnary.Increasing (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) := e.increasing

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.strictlyIncreasing

theorem identity : ¬ PartialUnary.Identity (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_identity

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_hasFixedPoint

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_involutive

theorem constant : ¬ PartialUnary.Constant (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_constant

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_idempotent

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_unipotent

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_potent

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_surjective

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_decreasing

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_strictlyDecreasing

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_periodic

theorem additive : ¬ PartialUnary.Additive (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_additive

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_multiplicative

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_subadditive

theorem even : ¬ PartialUnary.Even (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  e.not_even

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) := e.not_odd

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  fun h => by obtain ⟨_, h, _⟩ := h (-1); omega

theorem continuous :
    PartialUnary.Continuous (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  ExactRoots.continuous_of_discrete e.wellDefined

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  Orbits.partial_rising well_defined (fun a => 0 ≤ a) id (a := 0) le_rfl fun a h =>
    ⟨_, ⟨h, rfl⟩, by positivity, by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      show (n : ℤ) < 2 ^ n; exact_mod_cast Nat.lt_two_pow_self⟩

theorem exponential : PartialUnary.Exponential (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  fun a b x y ⟨p, h⟩ ⟨q, k⟩ => ⟨add_nonneg p q, by rw [← h, ← k, Int.natAbs_add_of_nonneg p q, pow_add]⟩

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (x := 2) (by decide) (by decide)

theorem extensive : PartialUnary.Extensive (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  fun a x ⟨p, e⟩ => by
  have := Nat.lt_two_pow_self (n := a.natAbs)
  have : (a.natAbs : Int) < 2 ^ a.natAbs := by exact_mod_cast this
  rw [← e]; omega

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  fun h => by
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 0 0 1 1 (by decide) (by decide)
  have k : (1 : Int) = v := k
  omega

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨n.natAbs, 2 ^ n.natAbs, ⟨by omega, by rw [Int.natAbs_natCast]⟩, by
    have := Nat.lt_two_pow_self (n := n.natAbs)
    have : (n.natAbs : Int) < 2 ^ n.natAbs := by exact_mod_cast this
    omega⟩

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  Steepness.not_isometry_part (a := 0) (x := 1) (by decide) (b := 2) (y := 4) (by decide) (by norm_num [Int.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  Steepness.faster_part (fun n => (n + 1 : ℕ)) (fun n => n) (fun n => 2 ^ (n + 1)) (fun n => 2 ^ n)
    (fun n => ⟨Int.natCast_nonneg _, by rw [Int.natAbs_natCast]⟩) (fun n => ⟨Int.natCast_nonneg _, by rw [Int.natAbs_natCast]⟩) fun n => by
    have : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    rw [Int.dist_eq, Int.dist_eq]; push_cast
    rw [show (n : ℝ) + 1 - n = 1 by ring, abs_one, mul_one]
    refine lt_of_lt_of_le ?_ (le_abs_self _); rw [pow_succ]; linarith

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => 2 * n) (fun n => 2 ^ (2 * n)) (FarAway.up fun n => by exact_mod_cast Nat.le_mul_of_pos_left n two_pos) (fun n => ⟨by positivity, by simp [Int.natAbs_mul]⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast (Nat.le_mul_of_pos_left n two_pos).trans Nat.lt_two_pow_self.le)
    (FarAway.nothing ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have := e.1
      omega))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 ≤ a ∧ 2 ^ a.natAbs = b : ℤ → ℤ → Prop) :=
  FarAway.not_oblique_int
    (FarAway.fast_on FarAway.int FarAway.int_top (fun n => 2 * n) (fun n => 2 ^ (2 * n)) (FarAway.up fun n => by exact_mod_cast Nat.le_mul_of_pos_left n two_pos) (fun n => ⟨by positivity, by simp [Int.natAbs_mul]⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.exp2_big n)
    (FarAway.nothing_slant ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have := e.1
      omega))

end unary.int.exp2
