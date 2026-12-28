import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Lattices
import Odbas.Generic

/-! (ℚ, max, min) -/

namespace pair.rat.max_min
open Odbas

theorem left_distributive : Pair.LeftDistributive (max : ℚ → ℚ → ℚ) min := Lattices.distributive

theorem absorptive : Pair.Absorptive (max : ℚ → ℚ → ℚ) min := Lattices.absorptive

end pair.rat.max_min
