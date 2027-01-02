import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (]-1;1[, mean) -/

namespace nary.interval_11_open.mean
open Odbas

private theorem ne : (⟨0, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1}) ≠ (⟨3 / 4, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1}) := fun h => absurd (congrArg Subtype.val h) (by norm_num)
private theorem third : (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ) (⟨1 / 2, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1}) * 3 = (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ) (⟨0, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1}) + 2 * (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ) (⟨3 / 4, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1}) := by norm_num

theorem closed : PartialNary.Closed (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.closed fun _ n =>
    ⟨⟨_, Mean.gt (fun x => x.2.1) n, Mean.lt (fun x => x.2.2) n⟩, rfl⟩

theorem well_defined :
    PartialNary.WellDefined (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.wellDefined Subtype.val_injective

theorem commutative :
    PartialNary.Commutative (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.commutative

theorem idempotent :
    PartialNary.Idempotent (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.idempotent

theorem flexible :
    PartialNary.Flexible (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.flexible

theorem cancellative :
    PartialNary.Cancellative (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.cancellative Subtype.val_injective

theorem replication_invariant :
    PartialNary.ReplicationInvariant (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.medial

theorem divisible :
    ¬ PartialNary.Divisible (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_divisible Subtype.val_injective (a := (⟨1 / 2, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1})) (b := (⟨-1 / 2, by norm_num⟩ : {x : ℝ // -1 < x ∧ x < 1})) fun x h => by
    have h : x.1 = 2 * (-1 / 2 : ℝ) - 1 / 2 := h
    have p := x.2.1
    rw [h] at p; norm_num at p

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_unital Subtype.val_injective ne

theorem absorbant :
    ¬ PartialNary.Absorbant (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_absorbant Subtype.val_injective ne

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_nearUnanimity Subtype.val_injective ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_malcev Subtype.val_injective ne

theorem associative :
    ¬ PartialNary.Associative (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_associative Subtype.val_injective ne third

theorem preassociative :
    ¬ PartialNary.Preassociative (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_preassociative Subtype.val_injective ne third

theorem totally_symmetric :
    ¬ PartialNary.TotallySymmetric (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_totallySymmetric Subtype.val_injective ne third

theorem conservative :
    ¬ PartialNary.Conservative (Odbas.Mean.of (Subtype.val : {x : ℝ // -1 < x ∧ x < 1} → ℝ)) :=
  Mean.not_conservative Subtype.val_injective ne third

end nary.interval_11_open.mean
