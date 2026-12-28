import Mathlib.Basic.Real.Basic
import Odbas.Orders
import Odbas.Generic

/-! (ℝ, +, ×, ≤) -/

namespace pair_order.real.add_mul_le
open Odbas

theorem non_negative_products :
    PairOrder.NonNegativeProducts ((· + ·) : ℝ → ℝ → ℝ) (· * ·) (· ≤ ·) :=
  Orders.nonNegativeProducts

end pair_order.real.add_mul_le
