import Odbas.SetLists

/-! (Set, ⋂) -/

namespace nary.set.inter
open Odbas

theorem closed : PartialNary.Closed Odbas.Sets.Inter := Sets.Inter.closed

theorem well_defined : PartialNary.WellDefined Odbas.Sets.Inter := Sets.Inter.wellDefined

theorem associative : PartialNary.Associative Odbas.Sets.Inter := Sets.Inter.associative

theorem flexible : PartialNary.Flexible Odbas.Sets.Inter := Sets.Inter.flexible

theorem commutative : PartialNary.Commutative Odbas.Sets.Inter := Sets.Inter.commutative

theorem unital : ¬ PartialNary.Unital Odbas.Sets.Inter := Sets.Inter.not_unital

theorem idempotent : PartialNary.Idempotent Odbas.Sets.Inter := Sets.Inter.idempotent

theorem cancellative : ¬ PartialNary.Cancellative Odbas.Sets.Inter := Sets.Inter.not_cancellative

theorem inversible : ¬ PartialNary.Inversible Odbas.Sets.Inter := Sets.Inter.not_inversible

theorem anticommutative : ¬ PartialNary.Anticommutative Odbas.Sets.Inter :=
  Sets.Inter.not_anticommutative

theorem absorbant : PartialNary.Absorbant Odbas.Sets.Inter := Sets.Inter.absorbant

end nary.set.inter
