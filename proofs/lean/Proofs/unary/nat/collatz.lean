import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.Bounds
import Odbas.Collatz
import Odbas.FarAway
import Odbas.Jumps
import Odbas.NearMisses

/-! (ℕ, C) -/

namespace unary.nat.collatz
open Odbas

theorem well_defined : Unary.WellDefined Odbas.collatz := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.collatz := fun _ => ⟨_, rfl⟩

theorem continuous : Unary.Continuous Odbas.collatz := continuous_of_discreteTopology

theorem identity : ¬ Unary.Identity Odbas.collatz := fun h => absurd (h 3) (by decide)

theorem anti_identity : ¬ Unary.AntiIdentity Odbas.collatz := fun h => absurd (h 0) (by decide)

theorem anti_identity_except : Unary.Except.AntiIdentity Odbas.collatz 0 := fun a h => by
  unfold Odbas.collatz; split <;> omega

theorem constant : ¬ Unary.Constant Odbas.collatz := fun h => absurd (h 1 0) (by decide)

theorem involutive : ¬ Unary.Involutive Odbas.collatz := fun h => absurd (h 3) (by decide)

theorem idempotent : ¬ Unary.Idempotent Odbas.collatz := fun h => absurd (h 3) (by decide)

theorem unipotent : ¬ Unary.Unipotent Odbas.collatz := fun h => absurd (h 3 0) (by decide)

theorem injective : ¬ Unary.Injective Odbas.collatz := fun h => h 1 8 (by decide) (by decide)

theorem decreasing : ¬ Unary.Decreasing Odbas.collatz :=
  fun h => absurd (h 2 3 (by decide)) (by decide)

theorem increasing : ¬ Unary.Increasing Odbas.collatz :=
  fun h => absurd (h 1 2 (by decide)) (by decide)

theorem strictly_increasing : ¬ Unary.StrictlyIncreasing Odbas.collatz :=
  fun h => absurd (h 1 2 (by decide)) (by decide)

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.collatz :=
  fun h => absurd (h 2 3 (by decide)) (by decide)

theorem additive : ¬ Unary.Additive Odbas.collatz := fun h => absurd (h 1 1) (by decide)

theorem multiplicative : ¬ Unary.Multiplicative Odbas.collatz :=
  fun h => absurd (h 1 1) (by decide)

theorem subadditive : ¬ Unary.Subadditive Odbas.collatz := fun h => absurd (h 1 2) (by decide)

theorem has_fixed_point : Unary.HasFixedPoint Odbas.collatz := ⟨0, rfl⟩

theorem surjective : Unary.Surjective Odbas.collatz := fun a => ⟨2 * a, collatz_even a⟩

theorem periodic : ¬ Unary.Periodic Odbas.collatz :=
  fun ⟨p, n, h⟩ => n (collatz_eq_zero (by have := h 0; rwa [zero_add] at this))

theorem potent : ¬ Unary.Potent Odbas.collatz := fun h => by
  -- the values of 3 are 10, 5, 16, 8, 4, 2, 1, 4, 2, 1…
  have : ∀ n, Falling (Unary.power Odbas.collatz 3 (n + 2)) := fun n => by
    induction n with
    | zero => show Falling 5; simp [Falling]
    | succ n ih => exact falling ih
  obtain ⟨n, h⟩ := h 3
  have := this n; rw [h] at this; exact absurd this (by simp [Falling, Odbas.collatz])

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.collatz :=
  ⟨0, rfl, fun y (h : Odbas.collatz y = y) => by unfold Odbas.collatz at h; split at h <;> omega⟩

theorem exponential : ¬ Unary.Exponential Odbas.collatz :=
  fun h => absurd (h 0 1) (by decide)

theorem extensive : ¬ Unary.Extensive Odbas.collatz :=
  fun h => absurd (h 2) (by decide)

theorem superadditive : ¬ Unary.Superadditive Odbas.collatz :=
  fun h => absurd (h 1 1) (by decide)

theorem bounded : ¬ Unary.Bounded Odbas.collatz :=
  Bounds.of_surjective surjective

theorem lipschitz : ¬ Unary.Lipschitz Odbas.collatz :=
  Jumps.collatz

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.collatz :=
  FarAway.discrete_total

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Odbas.collatz :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => 2 * n + 1) (fun n => 6 * n + 4)
    (FarAway.up fun n => by push_cast; omega) (fun n => by show Odbas.collatz _ = _; unfold Odbas.collatz; split <;> omega)
    fun n => by rw [Real.norm_natCast]; exact_mod_cast (by omega : n ≤ 6 * n + 4)))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.collatz :=
  FarAway.total_o <| FarAway.not_oblique_nat <|
  FarAway.slopes_on FarAway.nat FarAway.nat_top 3 (1 / 2) (by norm_num) 1 (fun n => 2 * n + 1) (fun n => 6 * n + 4) (fun n => 2 * n) (fun n => n)
    (FarAway.up fun n => by push_cast; omega) (FarAway.up fun n => by push_cast; omega)
    (fun n => by show Odbas.collatz _ = _; unfold Odbas.collatz; split <;> omega) (fun n => Odbas.collatz_even n)
    (fun n => by push_cast; ring_nf; norm_num) fun n => by push_cast; ring_nf; norm_num

end unary.nat.collatz
