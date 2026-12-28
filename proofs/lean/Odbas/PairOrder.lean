import Odbas.OperationOrder
import Odbas.Pair

/-! Properties of two operations and a relation on the same set, such as (ℤ, +, ×, ≤): the
`pair-order` kind. -/

namespace Odbas.PairOrder
open Binary Endorelation Pair OperationOrder
variable {S : Type u} (add mul : S → S → S) (R : S → S → Prop)

abbrev NonNegativeProducts : Prop :=
  ∃ z, Neutral add z ∧ ∀ a b, R z a → R z b → R z (mul a b)

abbrev OrderedSemiring : Prop := Semiring add mul ∧ PartialOrder R ∧ Compatible add R ∧
  NonNegativeProducts add mul R
abbrev PartiallyOrderedRing : Prop := Ring add mul ∧ PartialOrder R ∧ Compatible add R ∧
  NonNegativeProducts add mul R
abbrev OrderedRing : Prop := PartiallyOrderedRing add mul R ∧ TotalOrder R
abbrev OrderedField : Prop := OrderedRing add mul R ∧ Field add mul

end Odbas.PairOrder
