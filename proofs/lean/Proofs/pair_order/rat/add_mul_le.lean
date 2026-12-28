import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Orders
import Odbas.Generic

/-! (ℚ, +, ×, ≤) -/

namespace pair_order.rat.add_mul_le
open Odbas

theorem non_negative_products :
    PairOrder.NonNegativeProducts ((· + ·) : ℚ → ℚ → ℚ) (· * ·) (· ≤ ·) :=
  Orders.nonNegativeProducts

end pair_order.rat.add_mul_le
