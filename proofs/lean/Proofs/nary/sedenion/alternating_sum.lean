import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Alternating
import Odbas.Octonions

/-! (𝕊, ∑±) -/

namespace nary.sedenion.alternating_sum
open Odbas

theorem closed : Nary.Closed (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.closed

theorem well_defined :
    Nary.WellDefined (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.wellDefined

theorem cancellative :
    Nary.Cancellative (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.cancellative

theorem divisible : Nary.Divisible (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.divisible

theorem malcev : Nary.Malcev (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.malcev

theorem medial : Nary.Medial (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.medial

private theorem twice : (1 : Sedenion) + 1 ≠ 0 := fun h =>
  Hypercomplex.nsmul_ne 1 (by rw [← h, succ_nsmul, one_nsmul])

theorem absorbant : ¬ Nary.Absorbant (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_absorbant (a := (1 : Sedenion)) one_ne_zero

theorem idempotent :
    ¬ Nary.Idempotent (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_idempotent (a := (1 : Sedenion)) one_ne_zero

theorem replication_invariant :
    ¬ Nary.ReplicationInvariant (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_replicationInvariant (a := (1 : Sedenion)) one_ne_zero

theorem near_unanimity :
    ¬ Nary.NearUnanimity (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_nearUnanimity (a := (1 : Sedenion)) one_ne_zero

theorem barycentrically_associative :
    ¬ Nary.BarycentricallyAssociative (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_barycentricallyAssociative (a := (1 : Sedenion)) one_ne_zero

theorem totally_symmetric :
    ¬ Nary.TotallySymmetric (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_totallySymmetric (a := (1 : Sedenion)) one_ne_zero

theorem conservative :
    ¬ Nary.Conservative (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_conservative (a := (1 : Sedenion)) one_ne_zero

theorem commutative :
    ¬ Nary.Commutative (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_commutative (a := (1 : Sedenion)) twice

theorem cyclic : ¬ Nary.Cyclic (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_cyclic (a := (1 : Sedenion)) twice

theorem unital : ¬ Nary.Unital (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_unital (a := (1 : Sedenion)) twice

theorem inversible :
    ¬ Nary.Inversible (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_inversible (a := (1 : Sedenion)) twice

theorem anticommutative :
    ¬ Nary.Anticommutative (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_anticommutative (a := (1 : Sedenion)) twice

theorem conical : ¬ Nary.Conical (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_conical (a := (1 : Sedenion)) twice

theorem associative :
    ¬ Nary.Associative (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_associative (a := (1 : Sedenion)) twice

theorem preassociative :
    ¬ Nary.Preassociative (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_preassociative (a := (1 : Sedenion)) twice

theorem flexible : ¬ Nary.Flexible (Odbas.Alternating.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Alternating.not_flexible (a := (1 : Sedenion)) twice

end nary.sedenion.alternating_sum
