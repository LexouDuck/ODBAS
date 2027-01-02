import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℝ, mean) -/

namespace nary.real.mean
open Odbas

private theorem ne : (0 : ℝ) ≠ (3 : ℝ) := by norm_num
private theorem third : (id : ℝ → ℝ) (2 : ℝ) * 3 = (id : ℝ → ℝ) (0 : ℝ) + 2 * (id : ℝ → ℝ) (3 : ℝ) := by norm_num

theorem closed : PartialNary.Closed (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.closed fun _ _ => ⟨_, rfl⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.wellDefined Function.injective_id

theorem commutative : PartialNary.Commutative (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.flexible

theorem cancellative : PartialNary.Cancellative (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.cancellative Function.injective_id

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.medial

theorem divisible : PartialNary.Divisible (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.divisible Function.injective_id fun _ _ _ => ⟨_, rfl⟩

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_unital Function.injective_id ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_absorbant Function.injective_id ne

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_nearUnanimity Function.injective_id ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_malcev Function.injective_id ne

theorem associative : ¬ PartialNary.Associative (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_associative Function.injective_id ne third

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_preassociative Function.injective_id ne third

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_totallySymmetric Function.injective_id ne third

theorem conservative : ¬ PartialNary.Conservative (Odbas.Mean.of (id : ℝ → ℝ)) :=
  Mean.not_conservative Function.injective_id ne third

end nary.real.mean
