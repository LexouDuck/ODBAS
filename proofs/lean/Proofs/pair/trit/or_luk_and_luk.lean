import Odbas

/-! (𝕋, ⊕_Ł, ⊗_Ł) -/

namespace pair.trit.or_luk_and_luk
open Odbas Odbas.Pair

theorem left_distributive : ¬ LeftDistributive Odbas.Trit.strongOr Odbas.Trit.strongAnd :=
  by decide
theorem right_distributive : ¬ RightDistributive Odbas.Trit.strongOr Odbas.Trit.strongAnd :=
  by decide
theorem absorptive : ¬ Absorptive Odbas.Trit.strongOr Odbas.Trit.strongAnd := by decide
theorem modular : ¬ Modular Odbas.Trit.strongOr Odbas.Trit.strongAnd := by decide
theorem annihilating : Annihilating Odbas.Trit.strongOr Odbas.Trit.strongAnd := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Trit.strongOr Odbas.Trit.strongAnd := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Trit.strongOr Odbas.Trit.strongAnd :=
  by decide
theorem non_trivial : NonTrivial Odbas.Trit.strongOr Odbas.Trit.strongAnd := by decide
theorem no_zero_divisors : ¬ NoZeroDivisors Odbas.Trit.strongOr Odbas.Trit.strongAnd := by decide
theorem complemented : Complemented Odbas.Trit.strongOr Odbas.Trit.strongAnd := by decide

end pair.trit.or_luk_and_luk
