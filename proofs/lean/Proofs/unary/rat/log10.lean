import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.FarAway
import Odbas.RationalAsymptotes
import Odbas.RationalSlopes
import Odbas.RealExponentials
import Odbas.RealOrbits
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℚ, log₁₀) -/

namespace unary.rat.log10
open Odbas

private theorem two : padicValRat 2 10 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have five : padicValRat 2 (5 : ℕ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by norm_num)]; rfl
  rw [show (10 : ℚ) = (2 : ℕ) * (5 : ℕ) by norm_num, padicValRat.mul (by norm_num) (by norm_num), five, padicValRat.self one_lt_two]; rfl
private theorem e : Exponential (fun x a : ℚ => (10 : ℝ) ^ (x : ℝ) = a) 10 := Exponential.rat (by norm_num) (by norm_num)
private theorem smooth' : AllSmooth (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.rat_log_smooth (q := 10) (by norm_num) (by norm_num) two

theorem well_defined :
    PartialUnary.WellDefined (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.wellDefined e

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.antiIdentity e

theorem injective : PartialUnary.Injective (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.injective e

theorem increasing : PartialUnary.Increasing (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.increasing e

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.strictlyIncreasing e

theorem identity : ¬ PartialUnary.Identity (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_identity e

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_hasFixedPoint e

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_involutive e

theorem constant : ¬ PartialUnary.Constant (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_constant e

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_idempotent e

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_unipotent e

theorem potent : ¬ PartialUnary.Potent (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_potent e

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => by obtain ⟨x, h⟩ := h (1 / 2); exact Exponential.not_half (q := 10) (by norm_num) (by norm_num) two x h

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_decreasing e

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_strictlyDecreasing e

theorem periodic : ¬ PartialUnary.Periodic (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_periodic e

theorem additive : ¬ PartialUnary.Additive (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_additive e

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_multiplicative e

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_subadditive e

theorem even : ¬ PartialUnary.Even (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_even e

theorem odd : ¬ PartialUnary.Odd (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_odd e

theorem closed : ¬ PartialUnary.Closed (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_closed e

theorem convex : ¬ PartialUnary.Convex (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_convex e

theorem differentiable :
    PartialUnary.Differentiable (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) := smooth'.1

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  smooth'.2.1

theorem smooth : PartialUnary.Smooth (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  smooth'.2.2.1

theorem analytic : PartialUnary.Analytic (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  smooth'.2.2.2

theorem continuous : PartialUnary.Continuous (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.rat_log_continuous (q := 10) (by norm_num) (by norm_num)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Orbits.log_ends_part (Rat.cast : ℚ → ℝ) well_defined Orbits.log_ten_range.1 Orbits.log_ten_range.2
    fun x y h => by
      rw [← h]; exact ⟨by positivity, Real.log_rpow (by norm_num) _⟩

theorem exponential : ¬ PartialUnary.Exponential (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  SumsProducts.partial_exponential (a := 1) (b := 1) (x := 0) (y := 0) (by norm_num) (by norm_num) (by norm_num)

theorem logarithmic : PartialUnary.Logarithmic (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun a b x y h k => by
    show (10 : ℝ) ^ ((x + y : ℚ) : ℝ) = ((a * b : ℚ) : ℝ)
    rw [Rat.cast_add, Real.rpow_add (by norm_num), Rat.cast_mul]; exact congrArg₂ (· * ·) h k

theorem extensive : ¬ PartialUnary.Extensive (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => absurd (h 1 0 (by norm_num)) (by norm_num)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 100 100 2 2 (by norm_num) (by norm_num)
  have a : (10 : ℝ) ^ ((2 + 2 : ℚ) : ℝ) ≤ 10 ^ (v : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast l)
  rw [k] at a; norm_num at a

theorem bounded : ¬ PartialUnary.Bounded (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨10 ^ (⌈n⌉₊ + 1), (⌈n⌉₊ + 1 : ℕ), by push_cast; exact_mod_cast Real.rpow_natCast 10 (⌈n⌉₊ + 1), (Nat.le_ceil n).trans_lt (by push_cast; linarith)⟩

theorem concave : ¬ PartialUnary.Concave (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 10 1 (1 / 2) 1 0 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  -- v would be a whole number, but it is between two of them
  obtain ⟨m, rfl⟩ := Exponential.whole (by norm_num) (by norm_num) two k
  have a : ((m : ℚ) : ℝ) < 1 := by
    by_contra n
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 10 by norm_num) (not_lt.mp n)
    rw [k] at this; norm_num at this
  have a : (m : ℝ) < 1 := by exact_mod_cast a
  have a : m < 1 := by exact_mod_cast a
  have b : (1 / 2 : ℚ) ≤ m := l.trans' (by norm_num)
  have b : ((0 : ℚ)) < ((m : ℤ) : ℚ) := lt_of_lt_of_le (by norm_num) b
  have b : (0 : ℤ) < m := by exact_mod_cast b
  omega

theorem isometry : ¬ PartialUnary.Isometry (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 0) (by norm_num) (b := 10) (y := 1) (by norm_num) (by norm_num [Rat.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  RationalSlopes.log (q := 10) (by norm_num) (by norm_num)

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  FarAway.log_falls (q := 10) (by norm_num) (by norm_num)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  FarAway.log_climbs (q := 10) (by norm_num) (by norm_num)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => (10 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  FarAway.log_slant (q := 10) (by norm_num) (by norm_num)

end unary.rat.log10
