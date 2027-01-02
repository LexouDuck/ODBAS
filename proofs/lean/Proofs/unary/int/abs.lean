import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway
import Odbas.Jumps
import Odbas.Twice

/-! (ℤ, |…|) -/

namespace unary.int.abs
open Odbas Odbas.Unary

theorem closed : Closed (fun n : Int => (n.natAbs : Int)) := by intros; grind
theorem anti_identity : ¬ AntiIdentity (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0) (by decide)
theorem idempotent : Idempotent (fun n : Int => (n.natAbs : Int)) := by intros; grind
theorem unipotent : ¬ Unipotent (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined (fun n : Int => (n.natAbs : Int)) := by intros; grind
theorem decreasing : ¬ Decreasing (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)
theorem constant : ¬ Constant (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)

theorem even : Unary.Even (fun n : Int => (n.natAbs : Int)) :=
  fun a => by show ((-a).natAbs : Int) = a.natAbs; omega

theorem odd : ¬ Unary.Odd (fun n : Int => (n.natAbs : Int)) := fun h => absurd (h 1) (by decide)

theorem periodic : ¬ Unary.Periodic (fun n : Int => (n.natAbs : Int)) := fun ⟨p, n, h⟩ => n <| by
  have : ((0 + p).natAbs : Int) = (0 : Int).natAbs := h 0
  omega

theorem additive : ¬ Unary.Additive (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 1 (-1)) (by decide)

theorem multiplicative : Unary.Multiplicative (fun n : Int => (n.natAbs : Int)) := fun a b => by
  show ((a * b).natAbs : Int) = a.natAbs * b.natAbs; rw [Int.natAbs_mul]; exact Int.natCast_mul _ _

theorem subadditive : Unary.Subadditive (fun n : Int => (n.natAbs : Int)) :=
  fun a b => by show ((a + b).natAbs : Int) ≤ a.natAbs + b.natAbs; omega

theorem continuous : Unary.Continuous (fun n : Int => (n.natAbs : Int)) :=
  continuous_of_discreteTopology

theorem has_fixed_point : Unary.HasFixedPoint (fun n : Int => (n.natAbs : Int)) := ⟨0, rfl⟩

theorem increasing : ¬ Unary.Increasing (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h (-1) 0) (by decide)

-- Not proved here, though the rules may settle it: has-fixed-point, identity, involutive, injective, surjective, increasing, strictly-increasing

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun n : Int => (n.natAbs : Int)) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun n : Int => (n.natAbs : Int)) :=
  fun h => absurd (h 0 1) (by decide)

theorem extensive : Unary.Extensive (fun n : Int => (n.natAbs : Int)) :=
  fun a => Int.le_natAbs

theorem bounded : ¬ Unary.Bounded (fun n : Int => (n.natAbs : Int)) :=
  Bounds.of_extensive extensive

theorem lipschitz : Unary.Lipschitz (fun n : Int => (n.natAbs : Int)) :=
  Steepness.lipschitz 1 zero_le_one fun a b => by
    rw [Int.dist_eq, Int.dist_eq, one_mul]
    have := abs_abs_sub_abs_le (a : ℝ) b
    simpa using this

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun n : Int => (n.natAbs : Int)) :=
  FarAway.discrete_total

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (fun n : Int => (n.natAbs : Int)) :=
  FarAway.line 1 0 one_ne_zero (Set.mem_insert _ _) ((Filter.eventually_ge_atTop 0).mono fun a h => by omega)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun n : Int => (n.natAbs : Int)) :=
  FarAway.total_h (FarAway.not_horizontal_int
    (FarAway.flees_on FarAway.int (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => by show ((_ : ℤ).natAbs : ℤ) = n; omega) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl)
    (FarAway.flees_on FarAway.int (fun n => -n) (fun n => n) (FarAway.down fun n => le_rfl) (fun n => by show ((_ : ℤ).natAbs : ℤ) = n; omega) fun n => by simp only [Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, norm_neg, norm_pow, norm_mul, Real.norm_natCast, Real.norm_ofNat]; exact_mod_cast le_rfl))

end unary.int.abs
