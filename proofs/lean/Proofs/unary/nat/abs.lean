import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway

/-! (ℕ, |…|) -/

namespace unary.nat.abs
open Odbas Odbas.Unary

theorem closed : Closed (fun n : Nat => (n : Int).natAbs) := by intros; grind
theorem identity : Identity (fun n : Nat => (n : Int).natAbs) := by intros; grind
theorem anti_identity : ¬ AntiIdentity (fun n : Nat => (n : Int).natAbs) :=
  fun h => absurd (h 0) (by decide)
theorem involutive : Involutive (fun n : Nat => (n : Int).natAbs) := by intros; grind
theorem idempotent : Idempotent (fun n : Nat => (n : Int).natAbs) := by intros; grind
theorem unipotent : ¬ Unipotent (fun n : Nat => (n : Int).natAbs) :=
  fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined (fun n : Nat => (n : Int).natAbs) := by intros; grind
theorem injective : Injective (fun n : Nat => (n : Int).natAbs) := by intros; grind
theorem surjective : Surjective (fun n : Nat => (n : Int).natAbs) := fun _ => ⟨_, rfl⟩
theorem increasing : Increasing (fun n : Nat => (n : Int).natAbs) := by intros; grind
theorem strictly_increasing : StrictlyIncreasing (fun n : Nat => (n : Int).natAbs) :=
  by intros; grind
theorem decreasing : ¬ Decreasing (fun n : Nat => (n : Int).natAbs) :=
  fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing (fun n : Nat => (n : Int).natAbs) :=
  fun h => absurd (h 0 1) (by decide)
theorem constant : ¬ Constant (fun n : Nat => (n : Int).natAbs) :=
  fun h => absurd (h 0 1) (by decide)

theorem continuous : Unary.Continuous (fun n : Nat => (n : Int).natAbs) :=
  continuous_of_discreteTopology

-- Not proved here, though the rules may settle it: has-fixed-point

theorem bounded : ¬ Unary.Bounded (fun n : Nat => (n : Int).natAbs) :=
  Bounds.of_surjective surjective

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun n : Nat => (n : Int).natAbs) :=
  FarAway.discrete_total

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (fun n : Nat => (n : Int).natAbs) :=
  FarAway.line 1 0 one_ne_zero (Set.mem_singleton _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun n : Nat => (n : Int).natAbs) :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => (Real.norm_natCast n).ge))

end unary.nat.abs
