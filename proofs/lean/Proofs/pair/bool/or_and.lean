import Odbas

/-! (𝔹, ∨, ∧) -/

namespace pair.bool.or_and
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Bool.or Bool.and := by decide
theorem right_distributive : RightDistributive Bool.or Bool.and := by decide
theorem absorptive : Absorptive Bool.or Bool.and := by decide
theorem annihilating : Annihilating Bool.or Bool.and := by decide
theorem non_zero_inversible : NonZeroInversible Bool.or Bool.and := by decide
theorem non_trivial : NonTrivial Bool.or Bool.and := by decide
theorem no_zero_divisors : NoZeroDivisors Bool.or Bool.and := by decide
theorem complemented : Complemented Bool.or Bool.and := by decide
theorem anticommutative : ¬ Anticommutative Bool.or Bool.and := by decide

end pair.bool.or_and
