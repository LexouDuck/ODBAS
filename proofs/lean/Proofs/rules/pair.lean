import Odbas.Pair

/-! The rules of `data/rules.toml` for the `pair` kind. -/

namespace rules.pair
open Odbas Odbas.Pair
variable {S : Type u} (add mul : S → S → S)

theorem second_commutative_and_left_distributive_imp_right_distributive :
    Binary.Commutative mul → LeftDistributive add mul → RightDistributive add mul := by
  grind

theorem second_commutative_and_right_distributive_imp_left_distributive :
    Binary.Commutative mul → RightDistributive add mul → LeftDistributive add mul := by
  grind

end rules.pair
