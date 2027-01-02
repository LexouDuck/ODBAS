import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Alternating

/-! (ℂ, ∑±) -/

namespace nary.complex.alternating_sum
open Odbas

theorem closed : Nary.Closed (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.closed

theorem well_defined : Nary.WellDefined (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.wellDefined

theorem cancellative : Nary.Cancellative (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.cancellative

theorem divisible : Nary.Divisible (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.divisible

theorem malcev : Nary.Malcev (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.malcev

theorem medial : Nary.Medial (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.medial

theorem absorbant : ¬ Nary.Absorbant (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_absorbant (a := (1 : ℂ)) (by norm_num)

theorem idempotent : ¬ Nary.Idempotent (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_idempotent (a := (1 : ℂ)) (by norm_num)

theorem replication_invariant : ¬ Nary.ReplicationInvariant (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_replicationInvariant (a := (1 : ℂ)) (by norm_num)

theorem near_unanimity : ¬ Nary.NearUnanimity (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_nearUnanimity (a := (1 : ℂ)) (by norm_num)

theorem barycentrically_associative :
    ¬ Nary.BarycentricallyAssociative (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_barycentricallyAssociative (a := (1 : ℂ)) (by norm_num)

theorem totally_symmetric : ¬ Nary.TotallySymmetric (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_totallySymmetric (a := (1 : ℂ)) (by norm_num)

theorem conservative : ¬ Nary.Conservative (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_conservative (a := (1 : ℂ)) (by norm_num)

theorem commutative : ¬ Nary.Commutative (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_commutative (a := (1 : ℂ)) (by norm_num)

theorem cyclic : ¬ Nary.Cyclic (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_cyclic (a := (1 : ℂ)) (by norm_num)

theorem unital : ¬ Nary.Unital (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_unital (a := (1 : ℂ)) (by norm_num)

theorem inversible : ¬ Nary.Inversible (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_inversible (a := (1 : ℂ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_anticommutative (a := (1 : ℂ)) (by norm_num)

theorem conical : ¬ Nary.Conical (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_conical (a := (1 : ℂ)) (by norm_num)

theorem associative : ¬ Nary.Associative (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_associative (a := (1 : ℂ)) (by norm_num)

theorem preassociative : ¬ Nary.Preassociative (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_preassociative (a := (1 : ℂ)) (by norm_num)

theorem flexible : ¬ Nary.Flexible (Odbas.Alternating.sum : List ℂ → ℂ) :=
  Alternating.not_flexible (a := (1 : ℂ)) (by norm_num)

end nary.complex.alternating_sum
