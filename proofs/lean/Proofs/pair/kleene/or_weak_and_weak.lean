import Odbas

/-! (K₃, ∨_w, ∧_w) -/

namespace pair.kleene.or_weak_and_weak
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide
theorem right_distributive : RightDistributive Odbas.Kleene.orWeak Odbas.Kleene.andWeak :=
  by decide
theorem absorptive : ¬ Absorptive Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide
theorem modular : Modular Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide
theorem annihilating : ¬ Annihilating Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Kleene.orWeak Odbas.Kleene.andWeak :=
  by decide
theorem non_trivial : NonTrivial Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide
theorem no_zero_divisors : NoZeroDivisors Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide
theorem complemented : ¬ Complemented Odbas.Kleene.orWeak Odbas.Kleene.andWeak := by decide

end pair.kleene.or_weak_and_weak
