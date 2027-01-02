import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Alternating

/-! (ℝ, ∑±) -/

namespace nary.real.alternating_sum
open Odbas

theorem closed : Nary.Closed (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.closed

theorem well_defined : Nary.WellDefined (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.wellDefined

theorem cancellative : Nary.Cancellative (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.cancellative

theorem divisible : Nary.Divisible (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.divisible

theorem malcev : Nary.Malcev (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.malcev

theorem medial : Nary.Medial (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.medial

theorem absorbant : ¬ Nary.Absorbant (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_absorbant (a := (1 : ℝ)) (by norm_num)

theorem idempotent : ¬ Nary.Idempotent (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_idempotent (a := (1 : ℝ)) (by norm_num)

theorem replication_invariant : ¬ Nary.ReplicationInvariant (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_replicationInvariant (a := (1 : ℝ)) (by norm_num)

theorem near_unanimity : ¬ Nary.NearUnanimity (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_nearUnanimity (a := (1 : ℝ)) (by norm_num)

theorem barycentrically_associative :
    ¬ Nary.BarycentricallyAssociative (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_barycentricallyAssociative (a := (1 : ℝ)) (by norm_num)

theorem totally_symmetric : ¬ Nary.TotallySymmetric (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_totallySymmetric (a := (1 : ℝ)) (by norm_num)

theorem conservative : ¬ Nary.Conservative (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_conservative (a := (1 : ℝ)) (by norm_num)

theorem commutative : ¬ Nary.Commutative (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_commutative (a := (1 : ℝ)) (by norm_num)

theorem cyclic : ¬ Nary.Cyclic (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_cyclic (a := (1 : ℝ)) (by norm_num)

theorem unital : ¬ Nary.Unital (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_unital (a := (1 : ℝ)) (by norm_num)

theorem inversible : ¬ Nary.Inversible (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_inversible (a := (1 : ℝ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_anticommutative (a := (1 : ℝ)) (by norm_num)

theorem conical : ¬ Nary.Conical (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_conical (a := (1 : ℝ)) (by norm_num)

theorem associative : ¬ Nary.Associative (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_associative (a := (1 : ℝ)) (by norm_num)

theorem preassociative : ¬ Nary.Preassociative (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_preassociative (a := (1 : ℝ)) (by norm_num)

theorem flexible : ¬ Nary.Flexible (Odbas.Alternating.sum : List ℝ → ℝ) :=
  Alternating.not_flexible (a := (1 : ℝ)) (by norm_num)

end nary.real.alternating_sum
