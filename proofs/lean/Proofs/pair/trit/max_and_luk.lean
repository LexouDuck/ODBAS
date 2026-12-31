import Odbas

/-! (𝕋, max, ⊗_Ł) -/

namespace pair.trit.max_and_luk
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem right_distributive : RightDistributive Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem absorptive : ¬ Absorptive Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem modular : ¬ Modular Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem annihilating : Annihilating Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem non_trivial : NonTrivial Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem no_zero_divisors : ¬ NoZeroDivisors Odbas.Trit.max Odbas.Trit.strongAnd := by decide
theorem complemented : ¬ Complemented Odbas.Trit.max Odbas.Trit.strongAnd := by decide

end pair.trit.max_and_luk
