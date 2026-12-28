import Odbas.Orders

/-! (ℤ, ×, ≤) -/

namespace operation_order.int.mul_le
open Odbas Odbas.OperationOrder

theorem positively_ordered : ¬ PositivelyOrdered Int.mul ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem left_compatible : ¬ LeftCompatible Int.mul ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 (-1) (by decide)) (by decide)
theorem archimedean : OperationOrder.Archimedean Int.mul ((· ≤ ·) : Int → Int → Prop) :=
  Orders.mul_archimedean (R := ℤ)

end operation_order.int.mul_le
