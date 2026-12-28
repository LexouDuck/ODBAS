import Odbas

/-! (ℕ, +, ×, ≤) -/

namespace pair_order.nat.add_mul_le
open Odbas Odbas.PairOrder

theorem non_negative_products : NonNegativeProducts Nat.add Nat.mul ((· ≤ ·) : Nat → Nat → Prop) :=
  by intros; grind

end pair_order.nat.add_mul_le
