import Odbas.OperationOrder

/-! The rules of `data/rules.toml` for the `operation-order` kind. -/

namespace rules.operation_order
open Odbas Odbas.OperationOrder
variable {S : Type u} (op : S → S → S) (R : S → S → Prop)

theorem archimedean_imp_first_unital :
    Archimedean op R → Binary.Unital op :=
  fun ⟨e, n, _⟩ => ⟨e, n, fun y h => by rw [← (n y).2, (h e).1]⟩

theorem first_commutative_and_left_compatible_imp_right_compatible :
    Binary.Commutative op → LeftCompatible op R → RightCompatible op R := by
  grind

theorem first_commutative_and_right_compatible_imp_left_compatible :
    Binary.Commutative op → RightCompatible op R → LeftCompatible op R := by
  grind

end rules.operation_order
