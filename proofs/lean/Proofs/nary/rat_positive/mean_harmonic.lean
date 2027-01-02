import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℚ⁺*, mean_H) -/

namespace nary.rat_positive.mean_harmonic
open Odbas

private theorem ne : (⟨1, by norm_num⟩ : {x : ℚ // 0 < x}) ≠ (⟨4, by norm_num⟩ : {x : ℚ // 0 < x}) := fun h => absurd (congrArg Subtype.val h) (by norm_num)
private theorem third : (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ) (⟨2, by norm_num⟩ : {x : ℚ // 0 < x}) * 3 = (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ) (⟨1, by norm_num⟩ : {x : ℚ // 0 < x}) + 2 * (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ) (⟨4, by norm_num⟩ : {x : ℚ // 0 < x}) := by norm_num

theorem closed : PartialNary.Closed (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.closed fun l n =>
    ⟨⟨_, inv_pos.mpr (Mean.gt (t := 0) (fun x => inv_pos.mpr x.2) n)⟩, inv_inv _⟩

theorem well_defined :
    PartialNary.WellDefined (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.wellDefined (fun a b h => Subtype.ext (inv_injective h))

theorem commutative :
    PartialNary.Commutative (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.flexible

theorem cancellative :
    PartialNary.Cancellative (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.cancellative (fun a b h => Subtype.ext (inv_injective h))

theorem replication_invariant :
    PartialNary.ReplicationInvariant (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.medial

theorem divisible : ¬ PartialNary.Divisible (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_divisible (fun a b h => Subtype.ext (inv_injective h)) (a := (⟨1, by norm_num⟩ : {x : ℚ // 0 < x})) (b := (⟨3, by norm_num⟩ : {x : ℚ // 0 < x})) fun x h => by
    have h : x.1⁻¹ = 2 * (3 : ℚ)⁻¹ - 1⁻¹ := h
    have p := inv_pos.mpr x.2
    rw [h] at p; norm_num at p

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_unital (fun a b h => Subtype.ext (inv_injective h)) ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_absorbant (fun a b h => Subtype.ext (inv_injective h)) ne

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_nearUnanimity (fun a b h => Subtype.ext (inv_injective h)) ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_malcev (fun a b h => Subtype.ext (inv_injective h)) ne

theorem associative :
    ¬ PartialNary.Associative (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_associative (fun a b h => Subtype.ext (inv_injective h)) ne third

theorem preassociative :
    ¬ PartialNary.Preassociative (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_preassociative (fun a b h => Subtype.ext (inv_injective h)) ne third

theorem totally_symmetric :
    ¬ PartialNary.TotallySymmetric (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_totallySymmetric (fun a b h => Subtype.ext (inv_injective h)) ne third

theorem conservative :
    ¬ PartialNary.Conservative (Odbas.Mean.of (fun x => x.1⁻¹ : {x : ℚ // 0 < x} → ℚ)) :=
  Mean.not_conservative (fun a b h => Subtype.ext (inv_injective h)) ne third

end nary.rat_positive.mean_harmonic
