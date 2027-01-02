import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis

/-! ({∗}, +…) -/

namespace unary.unit.pos
open Odbas Odbas.Unary

theorem closed : Closed (id : Unit → Unit) := by decide
theorem has_fixed_point : HasFixedPoint (id : Unit → Unit) := by decide
theorem identity : Identity (id : Unit → Unit) := by decide
theorem anti_identity : ¬ AntiIdentity (id : Unit → Unit) := by decide
theorem involutive : Involutive (id : Unit → Unit) := by decide
theorem idempotent : Idempotent (id : Unit → Unit) := by decide
theorem unipotent : Unipotent (id : Unit → Unit) := by decide
theorem well_defined : WellDefined (id : Unit → Unit) := by decide
theorem injective : Injective (id : Unit → Unit) := by decide
theorem surjective : Surjective (id : Unit → Unit) := by decide
theorem constant : Constant (id : Unit → Unit) := by decide

theorem continuous : Unary.Continuous (id : Unit → Unit) := continuous_of_discreteTopology

theorem decreasing : Decreasing (id : Unit → Unit) := fun _ _ _ => le_rfl
theorem strictly_decreasing : StrictlyDecreasing (id : Unit → Unit) := fun _ _ h => absurd h (lt_irrefl _)

theorem bounded : Unary.Bounded (id : Unit → Unit) :=
  by decide

end unary.unit.pos
