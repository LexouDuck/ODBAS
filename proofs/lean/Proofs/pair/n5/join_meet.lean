import Odbas

/-! (N₅, ∨, ∧) -/

namespace pair.n5.join_meet
open Odbas Odbas.Pair

theorem left_distributive : ¬ LeftDistributive Odbas.Pentagon.join Odbas.Pentagon.meet :=
  by decide
theorem right_distributive : ¬ RightDistributive Odbas.Pentagon.join Odbas.Pentagon.meet :=
  by decide
theorem absorptive : Absorptive Odbas.Pentagon.join Odbas.Pentagon.meet := by decide
theorem modular : ¬ Modular Odbas.Pentagon.join Odbas.Pentagon.meet := by decide
theorem annihilating : Annihilating Odbas.Pentagon.join Odbas.Pentagon.meet := by decide
theorem anticommutative : ¬ Anticommutative Odbas.Pentagon.join Odbas.Pentagon.meet := by decide
theorem non_zero_inversible : ¬ NonZeroInversible Odbas.Pentagon.join Odbas.Pentagon.meet :=
  by decide
theorem non_trivial : NonTrivial Odbas.Pentagon.join Odbas.Pentagon.meet := by decide
theorem no_zero_divisors : ¬ NoZeroDivisors Odbas.Pentagon.join Odbas.Pentagon.meet := by decide
theorem complemented : Complemented Odbas.Pentagon.join Odbas.Pentagon.meet := by decide

end pair.n5.join_meet
