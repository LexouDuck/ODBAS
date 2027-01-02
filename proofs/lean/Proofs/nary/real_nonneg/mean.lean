import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℝ⁺, mean) -/

namespace nary.real_nonneg.mean
open Odbas

private theorem ne : (0 : NNReal) ≠ (3 : NNReal) := by norm_num
private theorem third : ((↑) : NNReal → ℝ) (2 : NNReal) * 3 = ((↑) : NNReal → ℝ) (0 : NNReal) + 2 * ((↑) : NNReal → ℝ) (3 : NNReal) := by norm_num

theorem closed : PartialNary.Closed (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.closed fun _ n => ⟨⟨_, Mean.ge (t := 0) (fun x => x.2) n⟩, rfl⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.wellDefined NNReal.coe_injective

theorem commutative : PartialNary.Commutative (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.flexible

theorem cancellative : PartialNary.Cancellative (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.cancellative NNReal.coe_injective

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.medial

theorem divisible : ¬ PartialNary.Divisible (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_divisible NNReal.coe_injective (a := (1 : NNReal)) (b := (0 : NNReal)) fun x h => by
    have h : (x : ℝ) = 2 * ((0 : NNReal) : ℝ) - ((1 : NNReal) : ℝ) := h
    have p : (0 : ℝ) ≤ x := x.2
    rw [h] at p; norm_num at p

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_unital NNReal.coe_injective ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_absorbant NNReal.coe_injective ne

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_nearUnanimity NNReal.coe_injective ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_malcev NNReal.coe_injective ne

theorem associative : ¬ PartialNary.Associative (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_associative NNReal.coe_injective ne third

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_preassociative NNReal.coe_injective ne third

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_totallySymmetric NNReal.coe_injective ne third

theorem conservative : ¬ PartialNary.Conservative (Odbas.Mean.of ((↑) : NNReal → ℝ)) :=
  Mean.not_conservative NNReal.coe_injective ne third

end nary.real_nonneg.mean
