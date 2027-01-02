import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway

/-! (ℕ, +…) -/

namespace unary.nat.pos
open Odbas Odbas.Unary

theorem closed : Closed (id : Nat → Nat) := by intros; grind
theorem identity : Identity (id : Nat → Nat) := by intros; grind
theorem anti_identity : ¬ AntiIdentity (id : Nat → Nat) := fun h => absurd (h 0) (by decide)
theorem involutive : Involutive (id : Nat → Nat) := by intros; grind
theorem idempotent : Idempotent (id : Nat → Nat) := by intros; grind
theorem unipotent : ¬ Unipotent (id : Nat → Nat) := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined (id : Nat → Nat) := by intros; grind
theorem injective : Injective (id : Nat → Nat) := by intros; grind
theorem surjective : Surjective (id : Nat → Nat) := fun _ => ⟨_, rfl⟩
theorem increasing : Increasing (id : Nat → Nat) := by intros; grind
theorem strictly_increasing : StrictlyIncreasing (id : Nat → Nat) := by intros; grind
theorem decreasing : ¬ Decreasing (id : Nat → Nat) := fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing (id : Nat → Nat) :=
  fun h => absurd (h 0 1) (by decide)
theorem constant : ¬ Constant (id : Nat → Nat) := fun h => absurd (h 0 1) (by decide)

theorem continuous : Unary.Continuous (id : Nat → Nat) := continuous_of_discreteTopology

-- Not proved here, though the rules may settle it: has-fixed-point

theorem bounded : ¬ Unary.Bounded (id : Nat → Nat) :=
  Bounds.of_surjective surjective

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : Nat → Nat) :=
  FarAway.discrete_total

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (id : Nat → Nat) :=
  FarAway.line 1 0 one_ne_zero (Set.mem_singleton _) (.of_forall fun a => by simp)

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (id : Nat → Nat) :=
  FarAway.total_h (FarAway.not_horizontal_nat (FarAway.flees_on FarAway.nat (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => rfl) fun n => (Real.norm_natCast n).ge))

end unary.nat.pos
