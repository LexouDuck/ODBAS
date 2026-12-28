import Odbas

/-! (ℤ, +, −) -/

namespace pair.int.add_sub
open Odbas Odbas.Pair

theorem left_distributive : ¬ LeftDistributive Int.add Int.sub :=
  fun h => absurd (h 1 0 0) (by decide)
theorem right_distributive : ¬ RightDistributive Int.add Int.sub :=
  fun h => absurd (h 1 0 0) (by decide)
theorem absorptive : ¬ Absorptive Int.add Int.sub := fun h => absurd (h 0 1) (by decide)
theorem non_zero_inversible : ¬ NonZeroInversible Int.add Int.sub := by grind
theorem anticommutative : Anticommutative Int.add Int.sub :=
  ⟨0, fun a => ⟨Int.add_zero a, Int.zero_add a⟩, fun a b => by show a - b + (b - a) = 0; omega⟩
theorem non_trivial : ¬ NonTrivial Int.add Int.sub := by grind

end pair.int.add_sub
