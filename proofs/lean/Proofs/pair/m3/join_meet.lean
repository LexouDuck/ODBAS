import Odbas

/-! (M₃, ∨, ∧) -/

namespace pair.m3.join_meet
open Odbas Odbas.Pair

theorem left_distributive : ¬ LeftDistributive Odbas.Diamond.join Odbas.Diamond.meet := by decide
theorem right_distributive : ¬ RightDistributive Odbas.Diamond.join Odbas.Diamond.meet :=
  by decide
theorem absorptive : Absorptive Odbas.Diamond.join Odbas.Diamond.meet := by decide
theorem modular : Modular Odbas.Diamond.join Odbas.Diamond.meet := by decide
theorem annihilating : Annihilating Odbas.Diamond.join Odbas.Diamond.meet := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Diamond.join Odbas.Diamond.meet := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Diamond.join Odbas.Diamond.meet :=
  by decide
theorem non_trivial : NonTrivial Odbas.Diamond.join Odbas.Diamond.meet := by decide
theorem no_zero_divisors : ¬ NoZeroDivisors Odbas.Diamond.join Odbas.Diamond.meet := by decide
theorem complemented : Complemented Odbas.Diamond.join Odbas.Diamond.meet := by decide

end pair.m3.join_meet
