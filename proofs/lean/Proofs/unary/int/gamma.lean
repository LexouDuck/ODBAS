import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Int
import Odbas.Bounds
import Odbas.ComplexOrbits
import Odbas.Domains
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NearMisses
import Odbas.Steepness
import Odbas.SumsProducts

/-! (ℤ, Γ) -/

namespace unary.int.gamma
open Odbas Odbas.Domains

theorem well_defined :
    PartialUnary.WellDefined (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  wellDefined

theorem closed :
    ¬ PartialUnary.Closed (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_closed (a := 0) (by decide)

theorem identity :
    ¬ PartialUnary.Identity (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_identity (a := 0) (by decide)

theorem involutive :
    ¬ PartialUnary.Involutive (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_involutive (a := 0) (by decide)

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  ⟨1, by decide⟩

theorem anti_identity :
    ¬ PartialUnary.AntiIdentity (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_antiIdentity (a := 1) (by decide)

theorem constant :
    ¬ PartialUnary.Constant (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_constant (a := 1) (b := 3) (x := 1) (by decide) (by decide)

theorem idempotent :
    ¬ PartialUnary.Idempotent (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_idempotent (a := 4) (x := 6) (by decide) (by decide)

theorem unipotent :
    ¬ PartialUnary.Unipotent (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_unipotent (a := 1) (x := 1) (y := 1) (b := 0) (by decide) (by decide) (by decide)

theorem potent :
    ¬ PartialUnary.Potent (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  fun h => by
  -- 4, 6, 120… never goes back down
  have up : ∀ n v, PartialUnary.Power (Domains.on (fun a : ℤ => 0 < a) fun a => ((a - 1).toNat.factorial : ℤ)) 4 (n + 2) v →
      7 ≤ v := fun n => by
    have step {v w : ℤ} (l : 6 ≤ v) (e : ((v - 1).toNat.factorial : ℤ) = w) : 7 ≤ w := by
      have : Nat.factorial 5 ≤ (v - 1).toNat.factorial := Nat.factorial_le (by omega)
      have k : Nat.factorial 5 = 120 := by decide
      omega
    induction n with
    | zero =>
      rintro v ⟨y, ⟨x, rfl, _, k⟩, _, l⟩
      exact step (by rw [← k]; decide) l
    | succ n ih => rintro v ⟨y, k, _, l⟩; exact step (by linarith [ih y k]) l
  obtain ⟨n, h⟩ := h 4
  exact absurd (up n 6 ((h 6).mpr (by decide))) (by decide)

theorem strictly_increasing_except :
    PartialUnary.Except.StrictlyIncreasing (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) 1 :=
  by
  rintro a b _ _ na nb ⟨ha, rfl⟩ ⟨hb, rfl⟩ l
  exact_mod_cast (Nat.factorial_lt (by omega)).mpr (show (a - 1).toNat < (b - 1).toNat by omega)

theorem injective :
    ¬ PartialUnary.Injective (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  fun h => absurd (h 1 2 1 (by decide) (by decide)) (by decide)

theorem injective_except :
    PartialUnary.Except.Injective (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) 1 :=
  by
  -- 0! = 1! is the only factorial that comes twice
  rintro a b _ na nb ⟨ha, rfl⟩ ⟨hb, e⟩
  rcases lt_trichotomy a b with l | l | l
  · exact absurd e.symm (strictly_increasing_except a b _ _ na nb ⟨ha, rfl⟩ ⟨hb, rfl⟩ l).ne
  · exact l
  · exact absurd e (strictly_increasing_except b a _ _ nb na ⟨hb, rfl⟩ ⟨ha, rfl⟩ l).ne

theorem surjective :
    ¬ PartialUnary.Surjective (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  fun h => by
  -- 3 is not a factorial: 2! = 2, and 3! = 6
  obtain ⟨a, _, e⟩ := h 3
  have e : (a - 1).toNat.factorial = 3 := by exact_mod_cast e
  rcases Nat.lt_or_ge (a - 1).toNat 3 with l | l
  · interval_cases h : (a - 1).toNat <;> simp_all [Nat.factorial]
  · have := Nat.factorial_le l; have k : Nat.factorial 3 = 6 := by decide
    omega

theorem increasing :
    PartialUnary.Increasing (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  fun a b x y ⟨h, e⟩ ⟨k, i⟩ l => by
  subst e i; exact_mod_cast Nat.factorial_le (by omega)

theorem strictly_increasing :
    ¬ PartialUnary.StrictlyIncreasing (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_strictlyIncreasing (a := 1) (b := 2) (x := 1) (y := 1) (by decide) (by decide) (by decide) (by decide)

theorem decreasing :
    ¬ PartialUnary.Decreasing (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_decreasing (a := 1) (b := 3) (x := 1) (y := 2) (by decide) (by decide) (by decide) (by decide)

theorem strictly_decreasing :
    ¬ PartialUnary.StrictlyDecreasing (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_strictlyDecreasing (a := 1) (b := 3) (x := 1) (y := 2) (by decide) (by decide) (by decide) (by decide)

theorem even :
    ¬ PartialUnary.Even (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_even (a := 1) (x := 1) (by decide) (by decide)

theorem odd :
    ¬ PartialUnary.Odd (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_odd (a := 1) (x := 1) (by decide) (by decide)

theorem periodic :
    ¬ PartialUnary.Periodic (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  fun ⟨p, n, h⟩ => by
  have a := ((h 0 1).not.mp (by decide))
  have b := (h (-p) 1).mpr.mt
  have k := (h 1 1).mp (by decide)
  rcases lt_or_gt_of_ne n with l | l
  · have := k.1; omega
  · have := ((h (1 - p) 1).mpr (by rw [sub_add_cancel]; decide)).1; omega

theorem additive :
    ¬ PartialUnary.Additive (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_additive (a := 1) (b := 1) (x := 1) (y := 1) (by decide) (by decide) (by decide)

theorem subadditive :
    ¬ PartialUnary.Subadditive (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_subadditive (a := 2) (b := 2) (x := 1) (y := 1) (by decide) (by decide) (by decide)

theorem multiplicative :
    ¬ PartialUnary.Multiplicative (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  not_multiplicative (a := 2) (b := 2) (x := 1) (y := 1) (by decide) (by decide) (by decide)

theorem continuous :
    PartialUnary.Continuous (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  Domains.continuous continuous_of_discreteTopology.continuousOn

theorem has_unique_fixed_point :
    PartialUnary.HasUniqueFixedPoint (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  ⟨1, by decide, fun y ⟨h, e⟩ => by
    -- (y − 1)! ≥ y from 4 on
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = n + 1 := ⟨(y - 1).toNat, by omega⟩
    have e : n.factorial = n + 1 := by rw [add_sub_cancel_right, Int.toNat_natCast] at e; exact_mod_cast e
    match n with
    | 0 => rfl
    | 1 => simp at e
    | 2 => simp at e
    | n + 3 =>
      have a := Nat.factorial_pos (n + 1)
      have : (n + 3).factorial = (n + 3) * ((n + 2) * (n + 1).factorial) := rfl
      have : (n + 3) * ((n + 2) * 1) ≤ (n + 3) * ((n + 2) * (n + 1).factorial) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
      nlinarith⟩

theorem eventually_periodic :
    ¬ PartialUnary.EventuallyPeriodic (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  Orbits.gamma well_defined (Nat.cast : ℕ → ℤ) Nat.cast_injective fun n h =>
    ⟨by omega, by rw [show ((n : ℤ) - 1).toNat = n - 1 by omega]⟩

theorem exponential :
    ¬ PartialUnary.Exponential (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  SumsProducts.partial_exponential (a := 2) (b := 2) (x := 1) (y := 1) (by decide) (by decide) (by decide)

theorem logarithmic :
    ¬ PartialUnary.Logarithmic (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  SumsProducts.partial_logarithmic_one well_defined (x := 1) (by decide) (by decide)

theorem extensive :
    ¬ PartialUnary.Extensive (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  fun h => absurd (h 3 2 (by decide)) (by decide)

theorem superadditive :
    ¬ PartialUnary.Superadditive (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  fun h => by
  obtain ⟨v, ⟨_, k⟩, l⟩ := h 1 1 1 1 (by decide) (by decide)
  have k : (1 : Int) = v := k
  omega

theorem bounded :
    ¬ PartialUnary.Bounded (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  Bounds.not_bounded_part fun n => ⟨n.natAbs + 2, ((n.natAbs + 1).factorial : ℤ), ⟨by omega, by congr 2; omega⟩, by
    have := Nat.self_le_factorial (n.natAbs + 1)
    omega⟩

theorem isometry :
    ¬ PartialUnary.Isometry (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  Steepness.not_isometry_part (a := 1) (x := 1) (by decide) (b := 2) (y := 1) (by decide) (by norm_num [Int.dist_eq])

theorem lipschitz :
    ¬ PartialUnary.Lipschitz (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  Steepness.faster_part (fun n => (n + 3 : ℕ) + 1) (fun n => (n + 2 : ℕ) + 1) (fun n => (n + 3).factorial) (fun n => (n + 2).factorial)
    (fun n => ⟨by omega, by rw [add_sub_cancel_right, Int.toNat_natCast]⟩) (fun n => ⟨by omega, by rw [add_sub_cancel_right, Int.toNat_natCast]⟩) fun n => by
    have : (n + 2 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.self_le_factorial (n + 2)
    have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [Int.dist_eq, Int.dist_eq, Nat.factorial_succ (n + 2)]; push_cast
    rw [show (n : ℝ) + 3 + 1 - (n + 2 + 1) = 1 by ring, abs_one, mul_one]
    refine lt_of_lt_of_le ?_ (le_abs_self _); nlinarith

theorem vertically_asymptotic :
    ¬ PartialUnary.VerticallyAsymptotic (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  FarAway.discrete

theorem horizontally_asymptotic :
    ¬ PartialUnary.HorizontallyAsymptotic (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => (n + 3 : ℕ)) (fun n => ((n + 2).factorial : ℕ)) (FarAway.up fun n => by push_cast; linarith) (fun n => ⟨by positivity, by rw [show ((n + 3 : ℕ) : ℤ) - 1 = (n + 2 : ℕ) by push_cast; ring, Int.toNat_natCast]⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast (Nat.le_add_right n 2).trans (Nat.self_le_factorial _))
    (FarAway.nothing ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have := e.1
      omega))

theorem obliquely_asymptotic :
    ¬ PartialUnary.ObliquelyAsymptotic (fun a b => 0 < a ∧ ((a - 1).toNat.factorial : ℤ) = b : ℤ → ℤ → Prop) :=
  FarAway.not_oblique_int
    (FarAway.fast_on FarAway.int FarAway.int_top (fun n => (n + 3 : ℕ)) (fun n => ((n + 2).factorial : ℕ)) (FarAway.up fun n => by push_cast; linarith) (fun n => ⟨by positivity, by rw [show ((n + 3 : ℕ) : ℤ) - 1 = (n + 2 : ℕ) by push_cast; ring, Int.toNat_natCast]⟩) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast FarAway.gamma_big n)
    (FarAway.nothing_slant ((Filter.eventually_lt_atBot 0).mono fun a h x e => by
      have := e.1
      omega))

end unary.int.gamma
