import Odbas

/-! (𝔹, ∨, ∧, ⇒) -/

namespace pair_order.bool.or_and_imp
open Odbas Odbas.PairOrder

theorem non_negative_products : NonNegativeProducts Bool.or Bool.and (Odbas.rel Odbas.Bool.imp) :=
  by decide

end pair_order.bool.or_and_imp
