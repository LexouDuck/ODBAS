import Odbas

/-! (𝔹, ∧, ⇒) -/

namespace operation_order.bool.and_imp
open Odbas Odbas.OperationOrder

theorem left_compatible : LeftCompatible Bool.and (Odbas.rel Odbas.Bool.imp) := by decide
theorem right_compatible : RightCompatible Bool.and (Odbas.rel Odbas.Bool.imp) := by decide
theorem positively_ordered : ¬ PositivelyOrdered Bool.and (Odbas.rel Odbas.Bool.imp) := by decide
theorem archimedean : Archimedean Bool.and (Odbas.rel Odbas.Bool.imp) := by simp +arith

end operation_order.bool.and_imp
