import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℚ⁺*, mean) -/

namespace nary.rat_positive.mean
open Odbas

private theorem ne : (⟨1, by norm_num⟩ : {x : ℚ // 0 < x}) ≠ (⟨4, by norm_num⟩ : {x : ℚ // 0 < x}) := fun h => absurd (congrArg Subtype.val h) (by norm_num)
private theorem third : (Subtype.val : {x : ℚ // 0 < x} → ℚ) (⟨3, by norm_num⟩ : {x : ℚ // 0 < x}) * 3 = (Subtype.val : {x : ℚ // 0 < x} → ℚ) (⟨1, by norm_num⟩ : {x : ℚ // 0 < x}) + 2 * (Subtype.val : {x : ℚ // 0 < x} → ℚ) (⟨4, by norm_num⟩ : {x : ℚ // 0 < x}) := by norm_num

theorem closed : PartialNary.Closed (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.closed fun _ n => ⟨⟨_, Mean.gt (t := 0) (fun x => x.2) n⟩, rfl⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.wellDefined Subtype.val_injective

theorem commutative : PartialNary.Commutative (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.flexible

theorem cancellative : PartialNary.Cancellative (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.cancellative Subtype.val_injective

theorem replication_invariant :
    PartialNary.ReplicationInvariant (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.medial

theorem divisible : ¬ PartialNary.Divisible (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_divisible Subtype.val_injective (a := (⟨3, by norm_num⟩ : {x : ℚ // 0 < x})) (b := (⟨1, by norm_num⟩ : {x : ℚ // 0 < x})) fun x h => by
    have h : x.1 = 2 * (1 : ℚ) - 3 := h
    have p := x.2
    rw [h] at p; norm_num at p

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_unital Subtype.val_injective ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_absorbant Subtype.val_injective ne

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_nearUnanimity Subtype.val_injective ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_malcev Subtype.val_injective ne

theorem associative : ¬ PartialNary.Associative (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_associative Subtype.val_injective ne third

theorem preassociative :
    ¬ PartialNary.Preassociative (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_preassociative Subtype.val_injective ne third

theorem totally_symmetric :
    ¬ PartialNary.TotallySymmetric (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_totallySymmetric Subtype.val_injective ne third

theorem conservative :
    ¬ PartialNary.Conservative (Odbas.Mean.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_conservative Subtype.val_injective ne third

end nary.rat_positive.mean
