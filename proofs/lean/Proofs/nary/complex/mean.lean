import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℂ, mean) -/

namespace nary.complex.mean
open Odbas

private theorem ne : (0 : ℂ) ≠ (3 : ℂ) := by norm_num
private theorem third : (id : ℂ → ℂ) (2 : ℂ) * 3 = (id : ℂ → ℂ) (0 : ℂ) + 2 * (id : ℂ → ℂ) (3 : ℂ) := by norm_num

theorem closed : PartialNary.Closed (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.closed fun _ _ => ⟨_, rfl⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.wellDefined Function.injective_id

theorem commutative : PartialNary.Commutative (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.flexible

theorem cancellative : PartialNary.Cancellative (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.cancellative Function.injective_id

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.medial

theorem divisible : PartialNary.Divisible (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.divisible Function.injective_id fun _ _ _ => ⟨_, rfl⟩

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_unital Function.injective_id ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_absorbant Function.injective_id ne

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_nearUnanimity Function.injective_id ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_malcev Function.injective_id ne

theorem associative : ¬ PartialNary.Associative (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_associative Function.injective_id ne third

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_preassociative Function.injective_id ne third

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_totallySymmetric Function.injective_id ne third

theorem conservative : ¬ PartialNary.Conservative (Odbas.Mean.of (id : ℂ → ℂ)) :=
  Mean.not_conservative Function.injective_id ne third

end nary.complex.mean
