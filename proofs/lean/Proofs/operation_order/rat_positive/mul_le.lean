import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Orders
import Odbas.Generic

/-! (ℚ⁺*, ×, ≤) -/

namespace operation_order.rat_positive.mul_le
open Odbas

theorem left_compatible :
    OperationOrder.LeftCompatible ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· ≤ ·) :=
  Orders.mul_leftCompatible

theorem positively_ordered :
    ¬ OperationOrder.PositivelyOrdered ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· ≤ ·) :=
  Orders.positive_not_positivelyOrdered

theorem archimedean :
    OperationOrder.Archimedean ((· * ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → {x : ℚ // 0 < x}) (· ≤ ·) :=
  Orders.positive_archimedean

end operation_order.rat_positive.mul_le
