import Odbas.Binary
import Odbas.Endorelation

/-! Properties of an operation and a relation on the same set, such as (ℤ, +, ≤): the
`operation-order` kind. -/

namespace Odbas.OperationOrder
open Binary Endorelation
variable {S : Type u} (op : S → S → S) (R : S → S → Prop)

abbrev LeftCompatible : Prop := ∀ a b c, R a b → R (op c a) (op c b)
abbrev RightCompatible : Prop := ∀ a b c, R a b → R (op a c) (op b c)
abbrev Compatible : Prop := LeftCompatible op R ∧ RightCompatible op R
abbrev PositivelyOrdered : Prop := ∀ a b, R a (op a b) ∧ R b (op a b)
abbrev Archimedean : Prop :=
  ∃ e, Neutral op e ∧ ∀ a b, R e a → e ≠ a → ∃ n, R b (power op a n)

abbrev OrderedSemigroup : Prop := Semigroup op ∧ PartialOrder R ∧ Compatible op R
abbrev OrderedMonoid : Prop := OrderedSemigroup op R ∧ Monoid op
abbrev OrderedGroup : Prop := OrderedMonoid op R ∧ Group op
abbrev TotallyOrderedMonoid : Prop := OrderedMonoid op R ∧ TotalOrder R
abbrev TotallyOrderedGroup : Prop := OrderedGroup op R ∧ TotalOrder R

end Odbas.OperationOrder
