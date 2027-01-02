import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Jumps
import Odbas.Orbits
import Odbas.Twice

/-! (ℕ, …!) -/

namespace unary.nat.factorial
open Odbas Odbas.Unary

theorem closed : Closed Odbas.Nat.factorial := by intros; grind
theorem identity : ¬ Identity Odbas.Nat.factorial := fun h => absurd (h 0) (by decide)
theorem anti_identity : ¬ AntiIdentity Odbas.Nat.factorial := fun h => absurd (h 1) (by decide)
theorem constant : ¬ Constant Odbas.Nat.factorial := fun h => absurd (h 0 2) (by decide)
theorem involutive : ¬ Involutive Odbas.Nat.factorial := fun h => absurd (h 0) (by decide)
theorem unipotent : ¬ Unipotent Odbas.Nat.factorial := fun h => absurd (h 0 2) (by decide)
theorem well_defined : WellDefined Odbas.Nat.factorial := by intros; grind
theorem injective : ¬ Injective Odbas.Nat.factorial := fun h => absurd (h 0 1) (by decide)
theorem strictly_increasing : ¬ StrictlyIncreasing Odbas.Nat.factorial :=
  fun h => absurd (h 0 1) (by decide)
theorem decreasing : ¬ Decreasing Odbas.Nat.factorial := fun h => absurd (h 0 2) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing Odbas.Nat.factorial :=
  fun h => absurd (h 0 1) (by decide)
theorem has_fixed_point : HasFixedPoint Odbas.Nat.factorial := ⟨1, rfl⟩
theorem idempotent : ¬ Idempotent Odbas.Nat.factorial := fun h => absurd (h 3) (by decide)

private theorem le_next (n : Nat) : Odbas.Nat.factorial n ≤ Odbas.Nat.factorial (n + 1) :=
  Nat.le_mul_of_pos_left _ n.succ_pos
theorem increasing : Increasing Odbas.Nat.factorial := fun a b h => by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (le_next _)

theorem additive : ¬ Unary.Additive Odbas.Nat.factorial := fun h => absurd (h 0 0) (by decide)

theorem multiplicative : ¬ Unary.Multiplicative Odbas.Nat.factorial :=
  fun h => absurd (h 2 2) (by decide)

theorem subadditive : ¬ Unary.Subadditive Odbas.Nat.factorial :=
  fun h => absurd (h 2 2) (by decide)

theorem continuous : Unary.Continuous Odbas.Nat.factorial := continuous_of_discreteTopology

theorem surjective : ¬ Unary.Surjective Odbas.Nat.factorial := fun h => by
  -- 3 is between 2! and 3!
  obtain ⟨x, hx⟩ := h 3
  rcases Nat.lt_or_ge x 3 with l | l
  · have : ∀ x < 3, Odbas.Nat.factorial x ≠ 3 := by decide
    exact this x l hx
  · have : Odbas.Nat.factorial 3 ≤ Odbas.Nat.factorial x := increasing 3 x l
    rw [hx] at this; exact absurd this (by decide)

theorem potent : ¬ Unary.Potent Odbas.Nat.factorial := fun h => by
  -- from 3: 6, 720… only goes up, as n < n! above 2
  have grow : ∀ n, 3 ≤ n → n < Odbas.Nat.factorial n := fun n h => by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      have : (n + 1) * 2 ≤ (n + 1) * Odbas.Nat.factorial n := Nat.mul_le_mul_left _ (by omega)
      show n + 1 < (n + 1) * Odbas.Nat.factorial n
      omega
  have up : ∀ n, 6 ≤ Unary.power Odbas.Nat.factorial 3 (n + 1) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => exact ih.trans (grow _ (by omega)).le
  obtain ⟨n, hn⟩ := h 3
  have := grow _ (by have := up n; omega : 3 ≤ Unary.power Odbas.Nat.factorial 3 (n + 1))
  have six : Odbas.Nat.factorial 3 = 6 := by decide
  have := up n
  have e : Odbas.Nat.factorial (Unary.power Odbas.Nat.factorial 3 (n + 1)) = Odbas.Nat.factorial 3 := hn
  omega

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.Nat.factorial :=
  Twice.two 1 2 (by decide) (by decide) (by decide)

private theorem up {n : Nat} (h : 3 ≤ n) : n < Odbas.Nat.factorial n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have : Odbas.Nat.factorial (n + 1) = (n + 1) * Odbas.Nat.factorial n := rfl
    nlinarith

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Odbas.Nat.factorial :=
  Orbits.rising (fun n => 3 ≤ n) id (a := 3) le_rfl fun n h => ⟨h.trans (up h).le, up h⟩

theorem exponential : ¬ Unary.Exponential Odbas.Nat.factorial :=
  fun h => absurd (h 2 2) (by decide)

theorem extensive : Unary.Extensive Odbas.Nat.factorial :=
  fun a => by
  induction a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have p : ∀ n, 1 ≤ Odbas.Nat.factorial n := fun n => by
      induction n with
      | zero => exact Nat.le_refl 1
      | succ n ih => exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) ih
    show n + 1 ≤ (n + 1) * Odbas.Nat.factorial n
    exact Nat.le_mul_of_pos_right _ (p n)

theorem superadditive : ¬ Unary.Superadditive Odbas.Nat.factorial :=
  fun h => absurd (h 0 0) (by decide)

theorem bounded : ¬ Unary.Bounded Odbas.Nat.factorial :=
  Bounds.of_extensive extensive

theorem lipschitz : ¬ Unary.Lipschitz Odbas.Nat.factorial :=
  fun h => Jumps.factorial (by
    have e : Odbas.Nat.factorial = _root_.Nat.factorial := funext fun n => by
      induction n with
      | zero => rfl
      | succ n ih => show (n + 1) * Odbas.Nat.factorial n = _; rw [ih]; rfl
    rwa [e] at h)

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.Nat.factorial :=
  FarAway.discrete_total

private theorem usual : ∀ n, Odbas.Nat.factorial n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [_root_.Nat.factorial_succ, ← usual n]; rfl

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Odbas.Nat.factorial :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n + 2) (fun n => (n + 2).factorial) (FarAway.up fun n => Nat.le_add_right _ _) (fun n => usual _) fun n => by rw [Real.norm_natCast]; exact_mod_cast (Nat.le_add_right n 2).trans (Nat.self_le_factorial _)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.Nat.factorial :=
  FarAway.total_o (FarAway.not_oblique_nat (FarAway.fast_on FarAway.nat FarAway.nat_top (fun n => n + 2) (fun n => (n + 2).factorial) (FarAway.up fun n => Nat.le_add_right _ _) (fun n => usual _) fun n => by rw [Real.norm_natCast, Real.norm_natCast]; exact_mod_cast FarAway.factorial_big n))

end unary.nat.factorial
