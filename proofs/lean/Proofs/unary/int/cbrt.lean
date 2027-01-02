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

/-! (ℤ, ³√…) -/

namespace unary.int.cbrt
open Odbas Odbas.ExactRoots

private theorem roots : Roots (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) (fun b => True) 3 where
  iff a b := ⟨fun h => ⟨trivial, h⟩, And.right⟩
  mono := fun a _ b _ l => (by decide : Odd 3).strictMono_pow l
  two_le := by decide
  one := trivial
  two := trivial
  mul _ _ := trivial
private theorem no (b : ℤ) : ¬ (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) 2 b := fun h =>
  cube_int b h

theorem well_defined : PartialUnary.WellDefined (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  ExactRoots.wellDefined roots

theorem injective : PartialUnary.Injective (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  ExactRoots.injective roots

theorem has_fixed_point : PartialUnary.HasFixedPoint (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  ExactRoots.hasFixedPoint roots

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  ExactRoots.strictlyIncreasing roots

theorem increasing : PartialUnary.Increasing (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  ExactRoots.increasing roots

theorem multiplicative : PartialUnary.Multiplicative (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  ExactRoots.multiplicative roots

theorem identity : ¬ PartialUnary.Identity (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_identity roots

theorem anti_identity : ¬ PartialUnary.AntiIdentity (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_antiIdentity roots

theorem constant : ¬ PartialUnary.Constant (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_constant roots

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_decreasing roots

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_strictlyDecreasing roots

theorem closed : ¬ PartialUnary.Closed (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_closed roots no

theorem involutive : ¬ PartialUnary.Involutive (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_involutive roots no

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_idempotent roots no

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_unipotent roots no

theorem potent : ¬ PartialUnary.Potent (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_potent roots no

theorem additive : ¬ PartialUnary.Additive (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_additive roots no

theorem subadditive : ¬ PartialUnary.Subadditive (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_subadditive roots no

theorem surjective : PartialUnary.Surjective (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  fun b => ⟨b ^ 3, rfl⟩

theorem periodic : ¬ PartialUnary.Periodic (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  not_periodic roots

theorem even : ¬ PartialUnary.Even (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  fun h => absurd (h 1 1 (one_pow 3)) (by norm_num)

theorem odd : PartialUnary.Odd (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  fun a x h => by rw [← h]; exact (by decide : Odd 3).neg_pow x

theorem continuous : PartialUnary.Continuous (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  continuous_of_discrete (ExactRoots.wellDefined roots)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem eventually_periodic : PartialUnary.EventuallyPeriodic (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  Orbits.int_roots well_defined (by norm_num) (fun a b h => ⟨h, fun e => by rw [← h, e]; norm_num⟩)

theorem exponential : ¬ PartialUnary.Exponential (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  SumsProducts.partial_exponential_zero well_defined (x := 1) (a := 1) (by norm_num) (by norm_num) (by norm_num)

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (x := 1) (by norm_num) (by norm_num)

theorem extensive : ¬ PartialUnary.Extensive (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  fun h => absurd (h 8 2 (by decide)) (by decide)

theorem superadditive : ¬ PartialUnary.Superadditive (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  fun h => by
  -- 1 + 1 has no root here
  obtain ⟨v, k, _⟩ := h 1 1 1 1 (by decide) (by decide)
  skip
  have k : v ^ 3 = 2 := k
  have k := congrArg Int.natAbs k
  rw [Int.natAbs_pow] at k
  have k : v.natAbs ^ 3 = 2 := k
  have a : v.natAbs < 2 := by by_contra l; have := Nat.pow_le_pow_left (not_lt.mp l) 3; omega
  interval_cases v.natAbs <;> omega

theorem bounded : ¬ PartialUnary.Bounded (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  Bounds.of_surjective_part surjective

theorem isometry : ¬ PartialUnary.Isometry (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) (by decide) (b := 8) (y := 2) (by decide) (by norm_num [Int.dist_eq])

theorem lipschitz : PartialUnary.Lipschitz (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  Jumps.contracting_int fun a b x y h k l => by
    subst h k
    rcases l.eq_or_lt with rfl | l
    · exact le_rfl
    · have q : 1 ≤ x ^ 2 + x * y + y ^ 2 := by
        by_contra n
        have : x ^ 2 + x * y + y ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
        have a : x = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
        have b : y = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
        omega
      nlinarith [mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr q)]

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => n ^ 3) (fun n => n) (FarAway.up fun n => by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num)) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl)
    (FarAway.flees_on FarAway.int (fun n => (-n) ^ 3) (fun n => -n) (FarAway.down fun n => by
      rw [Odd.neg_pow (by decide)]; exact neg_le_neg (by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => b ^ 3 = a : ℤ → ℤ → Prop) :=
  FarAway.not_oblique_int
    (FarAway.slow_on FarAway.int FarAway.int_top (fun n => n ^ 3) (fun n => n) (FarAway.up fun n => by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num)) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num))
    (FarAway.slow_on FarAway.int FarAway.int_bot (fun n => (-n) ^ 3) (fun n => -n) (FarAway.down fun n => by
      rw [Odd.neg_pow (by decide)]; exact neg_le_neg (by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => rfl) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num))

end unary.int.cbrt
