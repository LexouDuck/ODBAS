import Odbas

/-! (𝔹, ⊻, ∧) -/

namespace pair.bool.xor_and
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Bool.xor Bool.and := by decide
theorem right_distributive : RightDistributive Bool.xor Bool.and := by decide
theorem absorptive : ¬ Absorptive Bool.xor Bool.and := by decide
theorem annihilating : Annihilating Bool.xor Bool.and := by decide
theorem non_zero_inversible : NonZeroInversible Bool.xor Bool.and := by decide
theorem non_trivial : NonTrivial Bool.xor Bool.and := by decide
theorem no_zero_divisors : NoZeroDivisors Bool.xor Bool.and := by decide
theorem complemented : Complemented Bool.xor Bool.and := by decide
theorem anticommutative : Anticommutative Bool.xor Bool.and := by decide

end pair.bool.xor_and
