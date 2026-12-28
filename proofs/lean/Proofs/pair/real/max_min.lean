import Mathlib.Basic.Real.Basic
import Odbas.Lattices
import Odbas.Generic

/-! (ℝ, max, min) -/

namespace pair.real.max_min
open Odbas

theorem left_distributive : Pair.LeftDistributive (max : ℝ → ℝ → ℝ) min := Lattices.distributive

theorem absorptive : Pair.Absorptive (max : ℝ → ℝ → ℝ) min := Lattices.absorptive

end pair.real.max_min
