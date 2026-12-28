import Odbas

/-! (ℤ, max, min) -/

namespace pair.int.max_min
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive (max : Int → Int → Int) min := by intros; grind
theorem right_distributive : RightDistributive (max : Int → Int → Int) min := by intros; grind
theorem absorptive : Absorptive (max : Int → Int → Int) min := by intros; grind

-- Not proved here, though the rules may settle it: anticommutative

end pair.int.max_min
