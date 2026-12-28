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

theorem anticommutative_imp_first_unital :
    Anticommutative add mul → Binary.Unital add :=
  fun ⟨e, n, _⟩ => ⟨e, n, fun y h => by rw [← (n y).2, (h e).1]⟩

theorem annihilating_imp_second_absorbant :
    Annihilating add mul → Binary.Absorbant mul :=
  fun ⟨z, h⟩ => ⟨z, fun a => ⟨(h a).2.2, (h a).2.1⟩⟩
theorem non_zero_inversible_imp_first_unital :
    NonZeroInversible add mul → Binary.Unital add :=
  fun ⟨z, _, _, n, _⟩ => ⟨z, fun a => ⟨(n a).2, (n a).1⟩, fun y h => by rw [← (n y).1, (h z).1]⟩
theorem non_zero_inversible_imp_second_unital :
    NonZeroInversible add mul → Binary.Unital mul :=
  fun ⟨_, e, _, _, n, _⟩ => ⟨e, fun a => ⟨(n a).2, (n a).1⟩, fun y h => by rw [← (n y).1, (h e).1]⟩

end rules.pair
