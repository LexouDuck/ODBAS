import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NearMisses
import Odbas.Orbits
import Odbas.Twice

/-! (ℕ, F) -/

namespace unary.nat.fibonacci
open Odbas

/-- 1 is there twice. Without it, that is 0, 1, 2, 3, 5, 8… -/
private theorem climbs {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : a < b) : Nat.fib a < Nat.fib b := by
  rcases Nat.eq_zero_or_pos a with rfl | p
  · rw [Nat.fib_zero]; exact Nat.fib_pos.mpr h
  · exact Nat.fib_strictMonoOn (show 2 ≤ a by omega) (show 2 ≤ b by omega) h

theorem well_defined : Unary.WellDefined Nat.fib := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Nat.fib := fun _ => ⟨_, rfl⟩

theorem continuous : Unary.Continuous Nat.fib := continuous_of_discreteTopology

theorem identity : ¬ Unary.Identity Nat.fib := fun h => absurd (h 3) (by decide)

theorem anti_identity : ¬ Unary.AntiIdentity Nat.fib := fun h => absurd (h 0) (by decide)

theorem constant : ¬ Unary.Constant Nat.fib := fun h => absurd (h 1 0) (by decide)

theorem involutive : ¬ Unary.Involutive Nat.fib := fun h => absurd (h 3) (by decide)

theorem idempotent : ¬ Unary.Idempotent Nat.fib := fun h => absurd (h 4) (by decide)

theorem unipotent : ¬ Unary.Unipotent Nat.fib := fun h => absurd (h 4 0) (by decide)

theorem injective : ¬ Unary.Injective Nat.fib := fun h => h 1 2 (by decide) (by decide)

theorem injective_except : Unary.Except.Injective Nat.fib 1 := fun a b ha hb n => by
  rcases Nat.lt_or_gt_of_ne n with l | l
  · exact (climbs ha hb l).ne
  · exact (climbs hb ha l).ne'

theorem decreasing : ¬ Unary.Decreasing Nat.fib := fun h => absurd (h 2 3 (by decide)) (by decide)

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Nat.fib :=
  fun h => absurd (h 1 2 (by decide)) (by decide)

theorem strictly_increasing_except : Unary.Except.StrictlyIncreasing Nat.fib 1 :=
  fun _ _ => climbs

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Nat.fib :=
  fun h => absurd (h 2 3 (by decide)) (by decide)

theorem additive : ¬ Unary.Additive Nat.fib := fun h => absurd (h 1 1) (by decide)

theorem multiplicative : ¬ Unary.Multiplicative Nat.fib := fun h => absurd (h 2 2) (by decide)

theorem subadditive : ¬ Unary.Subadditive Nat.fib := fun h => absurd (h 2 3) (by decide)

theorem has_fixed_point : Unary.HasFixedPoint Nat.fib := ⟨0, rfl⟩

theorem increasing : Unary.Increasing Nat.fib := fun _ _ h => Nat.fib_mono h

theorem surjective : ¬ Unary.Surjective Nat.fib := fun h => by
  -- 3 is followed by 5
  obtain ⟨n, h⟩ := h 4
  rcases le_or_gt n 4 with l | l
  · interval_cases n <;> exact absurd h (by decide)
  · have : Nat.fib 5 ≤ Nat.fib n := Nat.fib_mono l
    rw [h] at this; exact absurd this (by decide)

theorem periodic : ¬ Unary.Periodic Nat.fib :=
  fun ⟨p, n, h⟩ => n (Nat.fib_eq_zero.mp (by have := h 0; rwa [zero_add] at this))

theorem potent : ¬ Unary.Potent Nat.fib := fun h => by
  -- the values of 4 are 3, 2, 1, 1, 1…
  have : ∀ n, Unary.power Nat.fib 4 (n + 2) ≤ 2 := fun n => by
    induction n with
    | zero => decide
    | succ n ih =>
      show Nat.fib (Unary.power Nat.fib 4 (n + 2)) ≤ 2
      generalize Unary.power Nat.fib 4 (n + 2) = x at ih ⊢
      interval_cases x <;> decide
  obtain ⟨n, h⟩ := h 4
  exact absurd (h ▸ this n) (by decide)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Nat.fib :=
  Twice.two 0 1 (by decide) (by decide) (zero_ne_one)

private theorem up {n : ℕ} (h : 7 ≤ n) : n < Nat.fib n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have a := Nat.le_fib_self (show 5 ≤ m by omega)
  have b := Nat.le_fib_self (show 5 ≤ m + 1 by omega)
  rw [Nat.fib_add_two]; omega

theorem eventually_periodic : ¬ Unary.EventuallyPeriodic Nat.fib :=
  Orbits.rising (fun n => 7 ≤ n) id (a := 7) le_rfl fun n h => ⟨h.trans (up h).le, up h⟩

theorem exponential : ¬ Unary.Exponential Nat.fib :=
  fun h => absurd (h 0 1) (by decide)

theorem extensive : ¬ Unary.Extensive Nat.fib :=
  fun h => absurd (h 2) (by decide)

theorem superadditive : ¬ Unary.Superadditive Nat.fib :=
  fun h => absurd (h 1 1) (by decide)

theorem bounded : ¬ Unary.Bounded Nat.fib :=
  Bounds.not_bounded fun n => ⟨n + 5, (Nat.lt_add_of_pos_right (by decide)).trans_le (Nat.le_fib_self (Nat.le_add_left 5 n))⟩

theorem lipschitz : ¬ Unary.Lipschitz Nat.fib :=
  Jumps.fibonacci

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Nat.fib :=
  FarAway.discrete_total

/-- Fibonacci numbers grow faster than any line. -/
private theorem big (n : ℕ) : n * (2 * (n + 5) + 1) ≤ Nat.fib (2 * (n + 5) + 1) := by
  rw [Nat.fib_two_mul_add_one]
  have := Nat.le_fib_self (show 5 ≤ n + 5 by omega); have := Nat.le_fib_self (show 5 ≤ n + 5 + 1 by omega)
  nlinarith

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Nat.fib :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => 2 * (n + 5) + 1) (fun n => Nat.fib (2 * (n + 5) + 1))
    (FarAway.up fun n => by push_cast; omega) (fun n => rfl)
    fun n => by rw [Real.norm_natCast]; exact_mod_cast (Nat.le_mul_of_pos_right n (by omega)).trans (big n)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Nat.fib :=
  FarAway.total_o (FarAway.not_oblique_nat (FarAway.fast_on FarAway.nat FarAway.nat_top (fun n => 2 * (n + 5) + 1) (fun n => Nat.fib (2 * (n + 5) + 1))
    (FarAway.up fun n => by push_cast; omega) (fun n => rfl)
    fun n => by rw [Real.norm_natCast, Real.norm_natCast]; exact_mod_cast big n))

end unary.nat.fibonacci
