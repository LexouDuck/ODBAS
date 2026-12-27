import Odbas

/-! (ℕ, max, min) -/

namespace pair.nat.max_min
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Nat.max Nat.min := by intros; grind
theorem right_distributive : RightDistributive Nat.max Nat.min := by intros; grind
theorem absorptive : Absorptive Nat.max Nat.min := by intros; grind

theorem annihilating : Annihilating Nat.max Nat.min :=
  ⟨0, fun a => ⟨⟨Nat.zero_max a, Nat.max_zero a⟩, Nat.zero_min a, Nat.min_zero a⟩⟩

-- Not proved here, though the rules may settle it: non-zero-inversible

end pair.nat.max_min
