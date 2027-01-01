import Odbas.ListSums

/-! (𝕊, ∏) -/

namespace nary.sedenion.prod
open Odbas

theorem closed : Nary.Closed (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.closed

theorem well_defined : Nary.WellDefined (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.wellDefined

theorem associative : ¬ Nary.Associative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_associative Sedenion.not_associative

theorem flexible : Nary.Flexible (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.flexible Sedenion.flexible

theorem commutative : ¬ Nary.Commutative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_commutative Sedenion.not_commutative

theorem unital : Nary.Unital (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.unital

theorem idempotent : ¬ Nary.Idempotent (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_idempotent

theorem cancellative : ¬ Nary.Cancellative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_cancellative

theorem inversible : ¬ Nary.Inversible (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_inversible

theorem anticommutative :
    ¬ Nary.Anticommutative (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.not_anticommutative

theorem absorbant : Nary.Absorbant (List.prod : List Odbas.Sedenion → Odbas.Sedenion) :=
  PairProduct.absorbant

end nary.sedenion.prod
