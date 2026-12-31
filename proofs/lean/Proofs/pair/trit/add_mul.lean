import Odbas

/-! (𝕋, +, ×) -/

namespace pair.trit.add_mul
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Trit.add Odbas.Trit.mul := by decide
theorem right_distributive : RightDistributive Odbas.Trit.add Odbas.Trit.mul := by decide
theorem absorptive : ¬ Absorptive Odbas.Trit.add Odbas.Trit.mul := by decide
theorem modular : ¬ Modular Odbas.Trit.add Odbas.Trit.mul := by decide
theorem annihilating : Annihilating Odbas.Trit.add Odbas.Trit.mul := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.add Odbas.Trit.mul := by decide
theorem non_zero_inversible : NonZeroInversible Odbas.Trit.add Odbas.Trit.mul := by decide
theorem non_trivial : NonTrivial Odbas.Trit.add Odbas.Trit.mul := by decide
theorem no_zero_divisors : NoZeroDivisors Odbas.Trit.add Odbas.Trit.mul := by decide
theorem complemented : ¬ Complemented Odbas.Trit.add Odbas.Trit.mul := by decide

end pair.trit.add_mul
