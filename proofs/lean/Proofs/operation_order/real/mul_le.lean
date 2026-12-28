import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Odbas.Orders
import Odbas.Generic

/-! (ℝ, ×, ≤) -/

namespace operation_order.real.mul_le
open Odbas

theorem left_compatible : ¬ OperationOrder.LeftCompatible ((· * ·) : ℝ → ℝ → ℝ) (· ≤ ·) :=
  Orders.mul_not_leftCompatible

theorem positively_ordered : ¬ OperationOrder.PositivelyOrdered ((· * ·) : ℝ → ℝ → ℝ) (· ≤ ·) :=
  Orders.mul_not_positivelyOrdered

theorem archimedean : OperationOrder.Archimedean ((· * ·) : ℝ → ℝ → ℝ) (· ≤ ·) :=
  Orders.mul_archimedean

end operation_order.real.mul_le
