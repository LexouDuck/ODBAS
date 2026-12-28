import Odbas.Orders

/-! (ℤ, +, ≤) -/

namespace operation_order.int.add_le
open Odbas Odbas.OperationOrder

theorem left_compatible : LeftCompatible Int.add ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem right_compatible : RightCompatible Int.add ((· ≤ ·) : Int → Int → Prop) :=
  by intros; grind
theorem positively_ordered : ¬ PositivelyOrdered Int.add ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 (-1)).1 (by decide)
theorem archimedean : OperationOrder.Archimedean Int.add ((· ≤ ·) : Int → Int → Prop) :=
  Orders.add_archimedean (G := ℤ)

end operation_order.int.add_le
