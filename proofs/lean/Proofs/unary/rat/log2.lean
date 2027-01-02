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

/-! (ℚ, log₂) -/

namespace unary.rat.log2
open Odbas

private theorem two : padicValRat 2 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicValRat.self one_lt_two
private theorem e : Exponential (fun x a : ℚ => (2 : ℝ) ^ (x : ℝ) = a) 2 := Exponential.rat le_rfl (by norm_num)
private theorem smooth' : AllSmooth (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.rat_log_smooth (q := 2) le_rfl (by norm_num) two

theorem well_defined :
    PartialUnary.WellDefined (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.wellDefined e

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.antiIdentity e

theorem injective : PartialUnary.Injective (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.injective e

theorem increasing : PartialUnary.Increasing (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.increasing e

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.strictlyIncreasing e

theorem identity : ¬ PartialUnary.Identity (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_identity e

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_hasFixedPoint e

theorem involutive : ¬ PartialUnary.Involutive (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_involutive e

theorem constant : ¬ PartialUnary.Constant (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_constant e

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_idempotent e

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_unipotent e

theorem potent : ¬ PartialUnary.Potent (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_potent e

theorem surjective : ¬ PartialUnary.Surjective (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => by obtain ⟨x, h⟩ := h (1 / 2); exact Exponential.not_half (q := 2) le_rfl (by norm_num) two x h

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_decreasing e

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_strictlyDecreasing e

theorem periodic : ¬ PartialUnary.Periodic (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_periodic e

theorem additive : ¬ PartialUnary.Additive (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_additive e

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_multiplicative e

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_subadditive e

theorem even : ¬ PartialUnary.Even (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_even e

theorem odd : ¬ PartialUnary.Odd (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_odd e

theorem closed : ¬ PartialUnary.Closed (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_closed e

theorem convex : ¬ PartialUnary.Convex (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.Log.not_convex e

theorem differentiable :
    PartialUnary.Differentiable (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) := smooth'.1

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  smooth'.2.1

theorem smooth : PartialUnary.Smooth (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  smooth'.2.2.1

theorem analytic : PartialUnary.Analytic (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  smooth'.2.2.2

theorem continuous : PartialUnary.Continuous (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Exponential.rat_log_continuous (q := 2) le_rfl (by norm_num)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    PartialUnary.EventuallyPeriodic (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Orbits.log_ends_part (Rat.cast : ℚ → ℝ) well_defined Orbits.log_two_range.1 Orbits.log_two_range.2
    fun x y h => by
      rw [← h]; exact ⟨by positivity, Real.log_rpow (by norm_num) _⟩

theorem exponential : ¬ PartialUnary.Exponential (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  SumsProducts.partial_exponential (a := 1) (b := 1) (x := 0) (y := 0) (by norm_num) (by norm_num) (by norm_num)

theorem logarithmic : PartialUnary.Logarithmic (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun a b x y h k => by
    show (2 : ℝ) ^ ((x + y : ℚ) : ℝ) = ((a * b : ℚ) : ℝ)
    rw [Rat.cast_add, Real.rpow_add (by norm_num), Rat.cast_mul]; exact congrArg₂ (· * ·) h k

theorem extensive : ¬ PartialUnary.Extensive (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => absurd (h 1 0 (by norm_num)) (by norm_num)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 4 4 2 2 (by norm_num) (by norm_num)
  have a : (2 : ℝ) ^ ((2 + 2 : ℚ) : ℝ) ≤ 2 ^ (v : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast l)
  rw [k] at a; norm_num at a

theorem bounded : ¬ PartialUnary.Bounded (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨2 ^ (⌈n⌉₊ + 1), (⌈n⌉₊ + 1 : ℕ), by push_cast; exact_mod_cast Real.rpow_natCast 2 (⌈n⌉₊ + 1), (Nat.le_ceil n).trans_lt (by push_cast; linarith)⟩

theorem concave : ¬ PartialUnary.Concave (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 4 2 (1 / 2) 2 1 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  -- v would be a whole number, but it is between two of them
  obtain ⟨m, rfl⟩ := Exponential.whole le_rfl (by norm_num) two k
  have a : ((m : ℚ) : ℝ) < 2 := by
    by_contra n
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (not_lt.mp n)
    rw [k] at this; norm_num at this
  have a : (m : ℝ) < 2 := by exact_mod_cast a
  have a : m < 2 := by exact_mod_cast a
  have b : (3 / 2 : ℚ) ≤ m := l.trans' (by norm_num)
  have b : ((1 : ℚ)) < ((m : ℤ) : ℚ) := lt_of_lt_of_le (by norm_num) b
  have b : (1 : ℤ) < m := by exact_mod_cast b
  omega

theorem isometry : ¬ PartialUnary.Isometry (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 0) (by norm_num) (b := 4) (y := 2) (by norm_num) (by norm_num [Rat.dist_eq])

theorem uniformly_continuous :
    ¬ PartialUnary.UniformlyContinuous (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  RationalSlopes.log (q := 2) le_rfl (by norm_num)

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  fun h => uniformly_continuous (Steepness.uniform_part h)

theorem vertically_asymptotic :
    PartialUnary.VerticallyAsymptotic (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  FarAway.log_falls (q := 2) (by norm_num) (by norm_num)

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  FarAway.log_climbs (q := 2) (by norm_num) (by norm_num)

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => (2 : ℝ) ^ (b : ℝ) = a : ℚ → ℚ → Prop) :=
  FarAway.log_slant (q := 2) (by norm_num) (by norm_num)

end unary.rat.log2
