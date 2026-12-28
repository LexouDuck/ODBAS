import Odbas.PairOrder

/-! The rules of `data/rules.toml` for the `pair-order` kind. -/

namespace rules.pair_order
open Odbas Odbas.PairOrder
variable {S : Type u} (add mul : S → S → S) (R : S → S → Prop)

theorem non_negative_products_imp_first_unital :
    NonNegativeProducts add mul R → Binary.Unital add :=
  fun ⟨e, n, _⟩ => ⟨e, n, fun y h => by rw [← (n y).2, (h e).1]⟩

end rules.pair_order
