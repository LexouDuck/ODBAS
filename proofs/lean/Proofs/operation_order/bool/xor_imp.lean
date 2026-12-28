import Odbas

/-! (𝔹, ⊻, ⇒) -/

namespace operation_order.bool.xor_imp
open Odbas Odbas.OperationOrder

theorem left_compatible : ¬ LeftCompatible Bool.xor (Odbas.rel Odbas.Bool.imp) := by decide
theorem right_compatible : ¬ RightCompatible Bool.xor (Odbas.rel Odbas.Bool.imp) := by decide
theorem positively_ordered : ¬ PositivelyOrdered Bool.xor (Odbas.rel Odbas.Bool.imp) := by decide
theorem archimedean : Archimedean Bool.xor (Odbas.rel Odbas.Bool.imp) :=
  ⟨false, by decide, fun a b _ n => ⟨0, by revert a b; decide⟩⟩

end operation_order.bool.xor_imp
