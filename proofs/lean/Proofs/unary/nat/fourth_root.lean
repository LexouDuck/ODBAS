import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.ExactRoots
import Odbas.FarAway
import Odbas.Jumps
import Odbas.RealOrbits
import Odbas.Steepness
import Odbas.Twice

/-! (ℕ, ⁴√…) -/

namespace unary.nat.fourth_root
open Odbas Odbas.ExactRoots

private theorem roots : Roots (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) (fun b => True) 4 where
  iff a b := ⟨fun h => ⟨trivial, h⟩, And.right⟩
  mono := fun a _ b _ l => Nat.pow_lt_pow_left l (by decide)
  two_le := by decide
  one := trivial
  two := trivial
  mul _ _ := trivial
private theorem no (b : ℕ) : ¬ (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) 2 b := fun h =>
  fourth_int b (by exact_mod_cast h)

theorem well_defined : PartialUnary.WellDefined (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  ExactRoots.wellDefined roots

theorem injective : PartialUnary.Injective (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  ExactRoots.injective roots

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  ExactRoots.hasFixedPoint roots

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  ExactRoots.strictlyIncreasing roots

theorem increasing : PartialUnary.Increasing (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  ExactRoots.increasing roots

theorem multiplicative : PartialUnary.Multiplicative (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  ExactRoots.multiplicative roots

theorem identity : ¬ PartialUnary.Identity (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_identity roots

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_antiIdentity roots

theorem constant : ¬ PartialUnary.Constant (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_constant roots

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_decreasing roots

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_strictlyDecreasing roots

theorem closed : ¬ PartialUnary.Closed (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_closed roots no

theorem involutive : ¬ PartialUnary.Involutive (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_involutive roots no

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_idempotent roots no

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_unipotent roots no

theorem potent : ¬ PartialUnary.Potent (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_potent roots no

theorem additive : ¬ PartialUnary.Additive (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_additive roots no

theorem subadditive : ¬ PartialUnary.Subadditive (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  not_subadditive roots no

theorem surjective : PartialUnary.Surjective (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  fun b => ⟨b ^ 4, rfl⟩

theorem continuous : PartialUnary.Continuous (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  continuous_of_discrete (ExactRoots.wellDefined roots)

theorem periodic : ¬ PartialUnary.Periodic (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  fun ⟨p, n, h⟩ => n <| by
  have : 1 ^ 4 = 1 + p := (h 1 1).mp rfl; omega

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem eventually_periodic : PartialUnary.EventuallyPeriodic (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  Orbits.nat_roots well_defined (by norm_num) fun _ _ h => h

theorem exponential : ¬ PartialUnary.Exponential (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  fun h => absurd (h 0 1 0 1 (by norm_num) (by norm_num)) (by norm_num)

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  fun h => absurd (h 1 1 1 1 (by norm_num) (by norm_num)) (by norm_num)

theorem extensive : ¬ PartialUnary.Extensive (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  fun h => absurd (h 16 2 (by decide)) (by decide)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  fun h => by
  -- 1 + 1 has no root here, as 1 is too little and 2 is too much
  obtain ⟨v, k, _⟩ := h 1 1 1 1 (by decide) (by decide)
  skip
  have k : v ^ 4 = 2 := k
  have a : v < 2 := by by_contra l; have := Nat.pow_le_pow_left (not_lt.mp l) 4; omega
  interval_cases v <;> omega

theorem bounded : ¬ PartialUnary.Bounded (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  Bounds.of_surjective_part surjective

theorem isometry : ¬ PartialUnary.Isometry (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) (by decide) (b := 16) (y := 2) (by decide) (by norm_num [Nat.dist_eq])

theorem lipschitz : PartialUnary.Lipschitz (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  Jumps.contracting fun a b x y h k l => by subst h k; exact Jumps.power_step (by decide) l

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n ^ 4) (fun n => n) (FarAway.up fun n => FarAway.power_up n (k := 4) (by norm_num)) (fun n => rfl) fun n => (Real.norm_natCast n).ge)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => b ^ 4 = a : ℕ → ℕ → Prop) :=
  FarAway.not_oblique_nat (FarAway.slow_on FarAway.nat FarAway.nat_top (fun n => n ^ 4) (fun n => n) (FarAway.up fun n => FarAway.power_up n (k := 4) (by norm_num)) (fun n => rfl) fun n => by rw [Real.norm_natCast, Real.norm_natCast]; exact_mod_cast FarAway.power_big n (k := 4) (by norm_num))

end unary.nat.fourth_root
