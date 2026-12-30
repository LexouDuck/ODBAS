import Odbas

/-! (K₃, ∨, ∧) -/

namespace pair.kleene.or_and
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem right_distributive : RightDistributive Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem absorptive : Absorptive Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem modular : Modular Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem annihilating : Annihilating Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem non_trivial : NonTrivial Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem no_zero_divisors : NoZeroDivisors Odbas.Kleene.or Odbas.Kleene.and := by decide
theorem complemented : ¬ Complemented Odbas.Kleene.or Odbas.Kleene.and := by decide

end pair.kleene.or_and
