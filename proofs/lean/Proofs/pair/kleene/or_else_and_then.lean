import Odbas

/-! (K₃, ||, &&) -/

namespace pair.kleene.or_else_and_then
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide
theorem right_distributive : ¬ RightDistributive Odbas.Kleene.orElse Odbas.Kleene.andThen :=
  by decide
theorem absorptive : Absorptive Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide
theorem modular : Modular Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide
theorem annihilating : ¬ Annihilating Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Kleene.orElse Odbas.Kleene.andThen :=
  by decide
theorem non_trivial : NonTrivial Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide
theorem no_zero_divisors : NoZeroDivisors Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide
theorem complemented : ¬ Complemented Odbas.Kleene.orElse Odbas.Kleene.andThen := by decide

end pair.kleene.or_else_and_then
