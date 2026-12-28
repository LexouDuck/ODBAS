import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic
import Odbas.Orders
import Odbas.Generic

/-! (ℝ⁺*, ×, ≤) -/

namespace operation_order.real_positive.mul_le
open Odbas

theorem left_compatible :
    OperationOrder.LeftCompatible ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) (· ≤ ·) :=
  Orders.mul_leftCompatible

theorem positively_ordered :
    ¬ OperationOrder.PositivelyOrdered ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) (· ≤ ·) :=
  Orders.positive_not_positivelyOrdered

theorem archimedean :
    OperationOrder.Archimedean ((· * ·) : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) (· ≤ ·) :=
  Orders.positive_archimedean

end operation_order.real_positive.mul_le
