import Odbas

/-! (𝕋, max, min) -/

namespace pair.trit.max_min
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Trit.max Odbas.Trit.min := by decide
theorem right_distributive : RightDistributive Odbas.Trit.max Odbas.Trit.min := by decide
theorem absorptive : Absorptive Odbas.Trit.max Odbas.Trit.min := by decide
theorem modular : Modular Odbas.Trit.max Odbas.Trit.min := by decide
theorem annihilating : Annihilating Odbas.Trit.max Odbas.Trit.min := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.max Odbas.Trit.min := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Trit.max Odbas.Trit.min := by decide
theorem non_trivial : NonTrivial Odbas.Trit.max Odbas.Trit.min := by decide
theorem no_zero_divisors : NoZeroDivisors Odbas.Trit.max Odbas.Trit.min := by decide
theorem complemented : ¬ Complemented Odbas.Trit.max Odbas.Trit.min := by decide

end pair.trit.max_min
