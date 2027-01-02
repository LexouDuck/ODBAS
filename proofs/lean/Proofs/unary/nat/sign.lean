import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.FarAway
import Odbas.Jumps
import Odbas.Twice

/-! (ℕ, sgn) -/

namespace unary.nat.sign
open Odbas

theorem closed : Odbas.Unary.Closed (fun n : Nat => if 0 < n then 1 else 0) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun n : Nat => if 0 < n then 1 else 0) :=
  ⟨0, rfl⟩

theorem identity : ¬ Odbas.Unary.Identity (fun n : Nat => if 0 < n then 1 else 0) :=
  fun h => absurd (h 2) (by decide)

theorem constant : ¬ Odbas.Unary.Constant (fun n : Nat => if 0 < n then 1 else 0) :=
  fun h => absurd (h 0 1) (by decide)

theorem constant_except : Unary.Except.Constant (fun n : Nat => if 0 < n then 1 else 0) 0 :=
  fun a b h k => by
  simp only [Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero k, if_true]

theorem idempotent : Odbas.Unary.Idempotent (fun n : Nat => if 0 < n then 1 else 0) :=
  fun a => by dsimp only; split <;> rfl

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun n : Nat => if 0 < n then 1 else 0) :=
  fun h => absurd (h 0 1) (by decide)

theorem well_defined : Odbas.Unary.WellDefined (fun n : Nat => if 0 < n then 1 else 0) :=
  fun _ _ h => by rw [h]

theorem increasing : Odbas.Unary.Increasing (fun n : Nat => if 0 < n then 1 else 0) :=
  fun a b h => by dsimp only; split <;> split <;> omega

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun n : Nat => if 0 < n then 1 else 0) :=
  fun h => absurd (h 0 1) (by decide)

theorem additive : ¬ Odbas.Unary.Additive (fun n : Nat => if 0 < n then 1 else 0) :=
  fun h => absurd (h 1 1) (by decide)

theorem multiplicative : Odbas.Unary.Multiplicative (fun n : Nat => if 0 < n then 1 else 0) :=
  fun a b => by
  dsimp only
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | g
  · simp
  simp [h, g, Nat.mul_pos h g]

theorem subadditive : Odbas.Unary.Subadditive (fun n : Nat => if 0 < n then 1 else 0) :=
  fun a b => by dsimp only; split <;> split <;> split <;> omega

theorem continuous : Unary.Continuous (fun n : Nat => if 0 < n then 1 else 0) :=
  continuous_of_discreteTopology

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun n : Nat => if 0 < n then 1 else 0) :=
  Twice.two 0 1 (by decide) (by decide) (by decide)

theorem exponential : ¬ Unary.Exponential (fun n : Nat => if 0 < n then 1 else 0) :=
  fun h => absurd (h 0 1) (by decide)

theorem extensive : ¬ Unary.Extensive (fun n : Nat => if 0 < n then 1 else 0) :=
  fun h => absurd (h 2) (by decide)

theorem bounded : Unary.Bounded (fun n : Nat => if 0 < n then 1 else 0) :=
  ⟨0, 1, by intro a; show 0 ≤ (if 0 < a then 1 else 0) ∧ (if 0 < a then 1 else 0) ≤ 1; split <;> decide⟩

theorem lipschitz : Unary.Lipschitz (fun n : Nat => if 0 < n then 1 else 0) :=
  Steepness.lipschitz 1 zero_le_one fun a b => by
    rcases eq_or_ne a b with rfl | n
    · simp
    · have l : (1 : ℝ) ≤ dist a b := by
        rw [Nat.dist_eq]; have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast n))
        exact_mod_cast this
      rw [one_mul]; refine le_trans ?_ l
      rw [Nat.dist_eq]; split <;> split <;> norm_num

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun n : Nat => if 0 < n then 1 else 0) :=
  FarAway.discrete_total

theorem horizontally_asymptotic :
    Unary.HorizontallyAsymptotic (fun n : Nat => if 0 < n then 1 else 0) :=
  FarAway.settled 1 (Set.mem_singleton _) ((Filter.eventually_gt_atTop 0).mono fun a h => if_pos h)

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun n : Nat => if 0 < n then 1 else 0) :=
  FarAway.total_o (FarAway.not_oblique_nat (FarAway.bounded_slant FarAway.nat FarAway.nat_top 1 fun a x (e : (if 0 < a then 1 else 0) = x) => by
    rw [Real.norm_natCast, ← e]; split <;> simp))

end unary.nat.sign
