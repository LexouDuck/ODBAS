import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Basic
import Odbas
import Odbas.Analysis

/-! (𝔹, ¬…) -/

namespace unary.bool.not
open Odbas Odbas.Unary

theorem closed : Closed Bool.not := by decide
theorem has_fixed_point : ¬ HasFixedPoint Bool.not := by decide
theorem identity : ¬ Identity Bool.not := by decide
theorem anti_identity : AntiIdentity Bool.not := by decide
theorem involutive : Involutive Bool.not := by decide
theorem idempotent : ¬ Idempotent Bool.not := by decide
theorem unipotent : ¬ Unipotent Bool.not := by decide
theorem well_defined : WellDefined Bool.not := by decide
theorem injective : Injective Bool.not := by decide
theorem surjective : Surjective Bool.not := by decide
theorem increasing : ¬ Increasing Bool.not := by decide
theorem strictly_increasing : ¬ StrictlyIncreasing Bool.not := by decide
theorem decreasing : Decreasing Bool.not := by decide
theorem strictly_decreasing : StrictlyDecreasing Bool.not := by decide
theorem constant : ¬ Constant Bool.not := by decide

theorem continuous : Unary.Continuous Bool.not := continuous_of_discreteTopology

theorem extensive : ¬ Unary.Extensive Bool.not :=
  by decide

theorem bounded : Unary.Bounded Bool.not :=
  by decide

end unary.bool.not
