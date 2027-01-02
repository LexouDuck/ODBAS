import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FarAway

/-! (ℤ, +…) -/

namespace unary.int.pos
open Odbas Odbas.Unary

theorem closed : Closed (id : Int → Int) := by intros; grind
theorem identity : Identity (id : Int → Int) := by intros; grind
theorem anti_identity : ¬ AntiIdentity (id : Int → Int) := fun h => absurd (h 0) (by decide)
theorem involutive : Involutive (id : Int → Int) := by intros; grind
theorem idempotent : Idempotent (id : Int → Int) := by intros; grind
theorem unipotent : ¬ Unipotent (id : Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem well_defined : WellDefined (id : Int → Int) := by intros; grind
theorem injective : Injective (id : Int → Int) := by intros; grind
theorem surjective : Surjective (id : Int → Int) := fun _ => ⟨_, rfl⟩
theorem increasing : Increasing (id : Int → Int) := by intros; grind
theorem strictly_increasing : StrictlyIncreasing (id : Int → Int) := by intros; grind
theorem decreasing : ¬ Decreasing (id : Int → Int) := fun h => absurd (h 0 1) (by decide)
theorem strictly_decreasing : ¬ StrictlyDecreasing (id : Int → Int) :=
  fun h => absurd (h 0 1) (by decide)
theorem constant : ¬ Constant (id : Int → Int) := fun h => absurd (h 0 1) (by decide)

theorem continuous : Unary.Continuous (id : Int → Int) := continuous_of_discreteTopology

-- Not proved here, though the rules may settle it: has-fixed-point

theorem bounded : ¬ Unary.Bounded (id : Int → Int) :=
  Bounds.of_surjective surjective

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (id : Int → Int) :=
  FarAway.discrete_total

end unary.int.pos
