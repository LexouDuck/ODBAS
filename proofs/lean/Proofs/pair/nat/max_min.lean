import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Generic

/-! (ℕ, max, min) -/

namespace pair.nat.max_min
open Odbas Odbas.Pair

theorem left_distributive : LeftDistributive Nat.max Nat.min := by intros; grind
theorem right_distributive : RightDistributive Nat.max Nat.min := by intros; grind
theorem absorptive : Absorptive Nat.max Nat.min := by intros; grind

theorem annihilating : Annihilating Nat.max Nat.min :=
  ⟨0, fun a => ⟨⟨Nat.zero_max a, Nat.max_zero a⟩, Nat.zero_min a, Nat.min_zero a⟩⟩

theorem anticommutative : ¬ Pair.Anticommutative Nat.max Nat.min := fun ⟨z, h, g⟩ => by
  have h0 : max z 0 = 0 := (h 0).2
  have h1 : max (min 1 1) (min 1 1) = z := g 1 1
  omega

theorem no_zero_divisors : Pair.NoZeroDivisors Nat.max Nat.min :=
  ⟨0, fun a => ⟨Nat.max_zero a, Nat.zero_max a⟩, fun a b h => by
  have : min a b = 0 := h
  omega⟩

-- Not proved here, though the rules may settle it: non-zero-inversible

end pair.nat.max_min
