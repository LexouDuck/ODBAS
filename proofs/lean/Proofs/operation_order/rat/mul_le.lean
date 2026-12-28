import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Orders
import Odbas.Generic

/-! (ℚ, ×, ≤) -/

namespace operation_order.rat.mul_le
open Odbas

theorem left_compatible : ¬ OperationOrder.LeftCompatible ((· * ·) : ℚ → ℚ → ℚ) (· ≤ ·) :=
  Orders.mul_not_leftCompatible

theorem positively_ordered : ¬ OperationOrder.PositivelyOrdered ((· * ·) : ℚ → ℚ → ℚ) (· ≤ ·) :=
  Orders.mul_not_positivelyOrdered

theorem archimedean : OperationOrder.Archimedean ((· * ·) : ℚ → ℚ → ℚ) (· ≤ ·) :=
  Orders.mul_archimedean

end operation_order.rat.mul_le
