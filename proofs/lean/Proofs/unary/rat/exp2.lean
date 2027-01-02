import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Orbits
import Odbas.RationalAsymptotes
import Odbas.RationalSlopes
import Odbas.RealExponentials
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℚ, 2^{…}) -/

namespace unary.rat.exp2
open Odbas

private theorem two : padicValRat 2 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicValRat.self one_lt_two
private theorem e : Exponential (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) 2 := Exponential.rat le_rfl (by norm_num)
private theorem smooth' : AllSmooth (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  Exponential.rat_smooth (q := 2) le_rfl (by norm_num) two

theorem well_defined :
    PartialUnary.WellDefined (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) := e.wellDefined

theorem anti_identity :
    PartialUnary.AntiIdentity (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) := e.antiIdentity

theorem injective : PartialUnary.Injective (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.injective

theorem increasing : PartialUnary.Increasing (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.increasing

theorem strictly_increasing :
    PartialUnary.StrictlyIncreasing (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.strictlyIncreasing

theorem identity : ¬ PartialUnary.Identity (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_identity

theorem has_fixed_point :
    ¬ PartialUnary.HasFixedPoint (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_hasFixedPoint

theorem involutive : ¬ PartialUnary.Involutive (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_involutive

theorem constant : ¬ PartialUnary.Constant (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_constant

theorem idempotent : ¬ PartialUnary.Idempotent (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_idempotent

theorem unipotent : ¬ PartialUnary.Unipotent (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_unipotent

theorem potent : ¬ PartialUnary.Potent (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_potent

theorem surjective : ¬ PartialUnary.Surjective (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_surjective

theorem decreasing : ¬ PartialUnary.Decreasing (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_decreasing

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_strictlyDecreasing

theorem periodic : ¬ PartialUnary.Periodic (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_periodic

theorem additive : ¬ PartialUnary.Additive (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_additive

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_multiplicative

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  e.not_subadditive

theorem even : ¬ PartialUnary.Even (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) := e.not_even

theorem odd : ¬ PartialUnary.Odd (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) := e.not_odd

theorem closed : ¬ PartialUnary.Closed (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  fun h => by obtain ⟨x, h⟩ := h (1 / 2); exact Exponential.not_half (q := 2) le_rfl (by norm_num) two x h

theorem convex : ¬ PartialUnary.Convex (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨x, h, _⟩ := h _ _ (1 / 2) _ _ e.at_one e.at_zero (by norm_num)
  exact Exponential.not_half (q := 2) le_rfl (by norm_num) two x (by convert h using 3; norm_num)

theorem differentiable :
    PartialUnary.Differentiable (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) := smooth'.1

theorem continuously_differentiable :
    PartialUnary.ContinuouslyDifferentiable (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  smooth'.2.1

theorem smooth : PartialUnary.Smooth (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  smooth'.2.2.1

theorem analytic : PartialUnary.Analytic (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  smooth'.2.2.2

theorem continuous : PartialUnary.Continuous (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  Exponential.rat_continuous (q := 2) le_rfl (by norm_num)

theorem has_unique_fixed_point :
    ¬ PartialUnary.HasUniqueFixedPoint (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  Twice.none has_fixed_point

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  Orbits.partial_rising well_defined (fun a => ∃ n : ℕ, a = n) id (a := 0) ⟨0, by simp⟩ fun a ⟨n, h⟩ =>
    ⟨(2 ^ n : ℕ), by rw [h]; push_cast; exact Real.rpow_natCast 2 n, ⟨_, rfl⟩, by
      rw [h]; show (n : ℚ) < (2 ^ n : ℕ); exact_mod_cast Nat.lt_two_pow_self⟩

theorem exponential : PartialUnary.Exponential (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  fun a b x y h k => by
    show (2 : ℝ) ^ ((a + b : ℚ) : ℝ) = ((x * y : ℚ) : ℝ)
    rw [Rat.cast_add, Real.rpow_add two_pos, Rat.cast_mul]; exact congrArg₂ (· * ·) h k

theorem logarithmic : ¬ PartialUnary.Logarithmic (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (x := 2) (by norm_num) (by norm_num)

theorem extensive : PartialUnary.Extensive (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  fun a x h => by
  have two (x : ℝ) : x ≤ 2 ^ x := by
    rcases lt_or_ge x 0 with n | p
    · exact n.le.trans (Real.rpow_pos_of_pos two_pos x).le
    · have a : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 ^ ⌊x⌋₊ := by exact_mod_cast Nat.lt_two_pow_self (n := ⌊x⌋₊)
      have b : (2 : ℝ) ^ (⌊x⌋₊ : ℝ) ≤ 2 ^ x := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le p)
      rw [Real.rpow_natCast] at b
      have c := Nat.lt_floor_add_one x
      push_cast at a; linarith
  have := two a; rw [h] at this; exact_mod_cast this

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 0 0 1 1 (by norm_num) (by norm_num)
  have k : (1 : ℝ) = v := by rw [← k]; norm_num
  have k : (1 : ℚ) = v := by exact_mod_cast k
  linarith

theorem bounded : ¬ PartialUnary.Bounded (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨(⌈n⌉₊ : ℕ), 2 ^ ⌈n⌉₊, by push_cast; exact_mod_cast Real.rpow_natCast 2 ⌈n⌉₊, (Nat.le_ceil n).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩

theorem concave : ¬ PartialUnary.Concave (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  fun h => by
  obtain ⟨v, k, l⟩ := h 0 2 (1 / 2) 1 4 (by norm_num) (by push_cast; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num) ⟨by norm_num, by norm_num⟩
  rw [show ((1 / 2 * 0 + (1 - 1 / 2) * 2 : ℚ) : ℝ) = 1 by norm_num, Real.rpow_one] at k
  have k : (2 : ℚ) = v := by exact_mod_cast k
  linarith

theorem isometry : ¬ PartialUnary.Isometry (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  Steepness.not_isometry_part (a := 0) (x := 1) (by norm_num) (b := 2) (y := 4) (by norm_num) (by norm_num [Rat.dist_eq])

theorem lipschitz : ¬ PartialUnary.Lipschitz (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  RationalSlopes.exp (q := 2) le_rfl (by norm_num)

theorem uniformly_continuous :
    PartialUnary.UniformlyContinuous (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  RationalSlopes.exp_uniform (q := 2) le_rfl (by norm_num) (by
    have := padicValRat.self (p := 2) (by norm_num); exact_mod_cast this)

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  FarAway.exp2_bounded

theorem horizontally_asymptotic :
    PartialUnary.HorizontallyAsymptotic (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  FarAway.exp2_settles

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => (2 : ℝ) ^ (a : ℝ) = b : ℚ → ℚ → Prop) :=
  FarAway.exp2_slant

end unary.rat.exp2
