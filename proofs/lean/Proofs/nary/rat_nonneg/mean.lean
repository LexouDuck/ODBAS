import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.NNRat.Defs
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℚ⁺, mean) -/

namespace nary.rat_nonneg.mean
open Odbas

private theorem ne : (0 : ℚ≥0) ≠ (3 : ℚ≥0) := by norm_num
private theorem third : ((↑) : ℚ≥0 → ℚ) (2 : ℚ≥0) * 3 = ((↑) : ℚ≥0 → ℚ) (0 : ℚ≥0) + 2 * ((↑) : ℚ≥0 → ℚ) (3 : ℚ≥0) := by norm_num

theorem closed : PartialNary.Closed (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.closed fun _ n => ⟨⟨_, Mean.ge (t := 0) (fun x => x.2) n⟩, rfl⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.wellDefined NNRat.coe_injective

theorem commutative : PartialNary.Commutative (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.flexible

theorem cancellative : PartialNary.Cancellative (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.cancellative NNRat.coe_injective

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.medial

theorem divisible : ¬ PartialNary.Divisible (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_divisible NNRat.coe_injective (a := (1 : ℚ≥0)) (b := (0 : ℚ≥0)) fun x h => by
    have h : (x : ℚ) = 2 * ((0 : ℚ≥0) : ℚ) - ((1 : ℚ≥0) : ℚ) := h
    have p : (0 : ℚ) ≤ x := x.2
    rw [h] at p; norm_num at p

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_unital NNRat.coe_injective ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_absorbant NNRat.coe_injective ne

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_nearUnanimity NNRat.coe_injective ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_malcev NNRat.coe_injective ne

theorem associative : ¬ PartialNary.Associative (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_associative NNRat.coe_injective ne third

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_preassociative NNRat.coe_injective ne third

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_totallySymmetric NNRat.coe_injective ne third

theorem conservative : ¬ PartialNary.Conservative (Odbas.Mean.of ((↑) : ℚ≥0 → ℚ)) :=
  Mean.not_conservative NNRat.coe_injective ne third

end nary.rat_nonneg.mean
