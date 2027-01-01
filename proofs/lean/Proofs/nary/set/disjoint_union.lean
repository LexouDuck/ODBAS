import Odbas.SetLists

/-! (Set, ∐) -/

namespace nary.set.disjoint_union
open Odbas

theorem closed : Nary.Closed Odbas.Sets.disjoint := Sets.Disjoint.closed

theorem well_defined : Nary.WellDefined Odbas.Sets.disjoint := Sets.Disjoint.wellDefined

theorem associative : ¬ Nary.Associative Odbas.Sets.disjoint := Sets.Disjoint.not_associative

theorem flexible : ¬ Nary.Flexible Odbas.Sets.disjoint := Sets.Disjoint.not_flexible

theorem commutative : ¬ Nary.Commutative Odbas.Sets.disjoint := Sets.Disjoint.not_commutative

theorem unital : ¬ Nary.Unital Odbas.Sets.disjoint := Sets.Disjoint.not_unital

theorem idempotent : ¬ Nary.Idempotent Odbas.Sets.disjoint := Sets.Disjoint.not_idempotent

theorem cancellative : Nary.Cancellative Odbas.Sets.disjoint := Sets.Disjoint.cancellative

theorem inversible : ¬ Nary.Inversible Odbas.Sets.disjoint := Sets.Disjoint.not_inversible

theorem anticommutative : ¬ Nary.Anticommutative Odbas.Sets.disjoint :=
  Sets.Disjoint.not_anticommutative

theorem absorbant : ¬ Nary.Absorbant Odbas.Sets.disjoint := Sets.Disjoint.not_absorbant

end nary.set.disjoint_union
