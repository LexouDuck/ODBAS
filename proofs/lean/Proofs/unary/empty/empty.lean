import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis

/-! (∅, ∅) -/

namespace unary.empty.empty
open Odbas Odbas.Unary

theorem closed : Closed (id : Empty → Empty) := by decide
theorem has_fixed_point : ¬ HasFixedPoint (id : Empty → Empty) := by decide
theorem identity : Identity (id : Empty → Empty) := by decide
theorem anti_identity : AntiIdentity (id : Empty → Empty) := by decide
theorem involutive : Involutive (id : Empty → Empty) := by decide
theorem idempotent : Idempotent (id : Empty → Empty) := by decide
theorem unipotent : Unipotent (id : Empty → Empty) := by decide
theorem well_defined : WellDefined (id : Empty → Empty) := by decide
theorem injective : Injective (id : Empty → Empty) := by decide
theorem surjective : Surjective (id : Empty → Empty) := by decide
theorem potent : Potent (id : Empty → Empty) := nofun
theorem constant : Constant (id : Empty → Empty) := by decide

theorem continuous : Unary.Continuous (id : Empty → Empty) := continuous_of_discreteTopology

theorem decreasing : Decreasing (id : Empty → Empty) := nofun
theorem strictly_decreasing : StrictlyDecreasing (id : Empty → Empty) := nofun

theorem bounded : ¬ Unary.Bounded (id : Empty → Empty) :=
  fun ⟨m, _⟩ => m.elim

end unary.empty.empty
