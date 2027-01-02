import Odbas

/-! (B₄, ∨, ∧) -/

namespace pair.belnap.or_and
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem right_distributive : RightDistributive Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem absorptive : Absorptive Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem modular : Modular Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem annihilating : Annihilating Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem non_trivial : NonTrivial Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem no_zero_divisors : ¬ NoZeroDivisors Odbas.Belnap.or Odbas.Belnap.and := by decide
theorem complemented : Complemented Odbas.Belnap.or Odbas.Belnap.and := by decide

end pair.belnap.or_and
