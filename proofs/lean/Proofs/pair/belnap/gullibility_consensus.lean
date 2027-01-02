import Odbas

/-! (B₄, ⊕, ⊗) -/

namespace pair.belnap.gullibility_consensus
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Belnap.gullibility Odbas.Belnap.consensus :=
  by decide
theorem right_distributive : RightDistributive Odbas.Belnap.gullibility Odbas.Belnap.consensus :=
  by decide
theorem absorptive : Absorptive Odbas.Belnap.gullibility Odbas.Belnap.consensus := by decide
theorem modular : Modular Odbas.Belnap.gullibility Odbas.Belnap.consensus := by decide
theorem annihilating : Annihilating Odbas.Belnap.gullibility Odbas.Belnap.consensus := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.gullibility Odbas.Belnap.consensus :=
  by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Belnap.gullibility Odbas.Belnap.consensus :=
  by decide
theorem non_trivial : NonTrivial Odbas.Belnap.gullibility Odbas.Belnap.consensus := by decide
theorem no_zero_divisors : ¬ NoZeroDivisors Odbas.Belnap.gullibility Odbas.Belnap.consensus :=
  by decide
theorem complemented : Complemented Odbas.Belnap.gullibility Odbas.Belnap.consensus := by decide

end pair.belnap.gullibility_consensus
