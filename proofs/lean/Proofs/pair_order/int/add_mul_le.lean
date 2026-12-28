import Odbas

/-! (ℤ, +, ×, ≤) -/

namespace pair_order.int.add_mul_le
open Odbas Odbas.PairOrder
theorem non_negative_products : NonNegativeProducts Int.add Int.mul ((· ≤ ·) : Int → Int → Prop) :=
  ⟨0, fun a => ⟨Int.add_zero a, Int.zero_add a⟩, fun _ _ => Int.mul_nonneg⟩

end pair_order.int.add_mul_le
