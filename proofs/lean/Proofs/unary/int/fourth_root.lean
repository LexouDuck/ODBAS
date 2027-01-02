import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.ExactRoots
import Odbas.FarAway
import Odbas.Jumps
import Odbas.RealOrbits
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℤ, ⁴√…) -/

namespace unary.int.fourth_root
open Odbas Odbas.ExactRoots

private theorem roots : Roots (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) (fun b => 0 ≤ b) 4 where
  iff a b := Iff.rfl
  mono := fun a h b _ l => pow_lt_pow_left₀ l h four_ne_zero
  two_le := by decide
  one := zero_le_one
  two := zero_le_two
  mul h k := mul_nonneg h k
private theorem no (b : ℤ) : ¬ (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) 2 b := fun h =>
  fourth_int b (h.2)

theorem well_defined : PartialUnary.WellDefined (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  ExactRoots.wellDefined roots

theorem injective : PartialUnary.Injective (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  ExactRoots.injective roots

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  ExactRoots.hasFixedPoint roots

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  ExactRoots.strictlyIncreasing roots

theorem increasing : PartialUnary.Increasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  ExactRoots.increasing roots

theorem multiplicative :
    PartialUnary.Multiplicative (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  ExactRoots.multiplicative roots

theorem identity : ¬ PartialUnary.Identity (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_identity roots

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_antiIdentity roots

theorem constant : ¬ PartialUnary.Constant (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_constant roots

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_decreasing roots

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_strictlyDecreasing roots

theorem closed : ¬ PartialUnary.Closed (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_closed roots no

theorem involutive : ¬ PartialUnary.Involutive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_involutive roots no

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_idempotent roots no

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_unipotent roots no

theorem potent : ¬ PartialUnary.Potent (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_potent roots no

theorem additive : ¬ PartialUnary.Additive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_additive roots no

theorem subadditive : ¬ PartialUnary.Subadditive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_subadditive roots no

theorem surjective : ¬ PartialUnary.Surjective (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  fun h => by
  obtain ⟨a, h, _⟩ := h (-1); exact absurd h (by decide)

theorem periodic : ¬ PartialUnary.Periodic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  not_periodic roots

theorem even : ¬ PartialUnary.Even (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  fun h => absurd ((roots.iff _ _).mp (h 1 1 (at_one roots))).2 (by norm_num)

theorem odd : ¬ PartialUnary.Odd (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  fun h => absurd ((roots.iff _ _).mp (h 1 1 (at_one roots))).1 (by norm_num)

theorem continuous : PartialUnary.Continuous (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  continuous_of_discrete (ExactRoots.wellDefined roots)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  Orbits.int_roots well_defined (by norm_num) (fun a b h => ⟨h.2, fun e => by have := h.1; rw [e] at this; norm_num at this⟩)

theorem exponential : ¬ PartialUnary.Exponential (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined (x := 1) (a := 1) (by norm_num) (by norm_num) (by norm_num)

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (x := 1) (by norm_num) (by norm_num)

theorem extensive : ¬ PartialUnary.Extensive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  fun h => absurd (h 16 2 (by decide)) (by decide)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  fun h => by
  -- 1 + 1 has no root here
  obtain ⟨v, k, _⟩ := h 1 1 1 1 (by decide) (by decide)
  have k := k.2
  have k : v ^ 4 = 2 := k
  have k := congrArg Int.natAbs k
  rw [Int.natAbs_pow] at k
  have k : v.natAbs ^ 4 = 2 := k
  have a : v.natAbs < 2 := by by_contra l; have := Nat.pow_le_pow_left (not_lt.mp l) 4; omega
  interval_cases v.natAbs <;> omega

theorem bounded : ¬ PartialUnary.Bounded (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨((n.natAbs : Int) + 1) ^ 4, n.natAbs + 1, ⟨by omega, rfl⟩, by omega⟩

theorem isometry : ¬ PartialUnary.Isometry (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) (by decide) (b := 16) (y := 2) (by decide) (by norm_num [Int.dist_eq])

theorem lipschitz : PartialUnary.Lipschitz (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  Jumps.contracting_int fun a b x y h k l => by
    obtain ⟨x0, rfl⟩ := h; obtain ⟨y0, rfl⟩ := k
    lift x to ℕ using x0; lift y to ℕ using y0
    exact_mod_cast Jumps.power_step (k := 4) (by decide) (by exact_mod_cast l)

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => n ^ 4) (fun n => n) (FarAway.up fun n => by exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)) (fun n => ⟨by positivity, rfl⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl)
    (FarAway.nothing ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have : 0 ≤ a := e.2 ▸ by positivity
      omega))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 ≤ b ∧ b ^ 4 = a : ℤ → ℤ → Prop) :=
  FarAway.not_oblique_int
    (FarAway.slow_on FarAway.int FarAway.int_top (fun n => n ^ 4) (fun n => n) (FarAway.up fun n => by exact_mod_cast FarAway.power_up n (k := 4) (by norm_num)) (fun n => ⟨by positivity, rfl⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num))
    (FarAway.nothing_slant ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have : 0 ≤ a := e.2 ▸ by positivity
      omega))

end unary.int.fourth_root
