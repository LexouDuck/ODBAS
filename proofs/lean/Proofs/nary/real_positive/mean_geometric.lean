import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℝ⁺*, mean_G) -/

namespace nary.real_positive.mean_geometric
open Odbas

private theorem ne : (⟨1, by norm_num⟩ : {x : ℝ // 0 < x}) ≠ (⟨8, by norm_num⟩ : {x : ℝ // 0 < x}) := fun h => absurd (congrArg Subtype.val h) (by norm_num)
private theorem third : (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ) (⟨4, by norm_num⟩ : {x : ℝ // 0 < x}) * 3 = (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ) (⟨1, by norm_num⟩ : {x : ℝ // 0 < x}) + 2 * (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ) (⟨8, by norm_num⟩ : {x : ℝ // 0 < x}) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  show Real.log 4 * 3 = Real.log 1 + 2 * Real.log 8
  rw [h4, h8, Real.log_one]; ring

theorem closed : PartialNary.Closed (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.closed fun l _ => ⟨⟨Real.exp _, Real.exp_pos _⟩, Real.log_exp _⟩

theorem well_defined :
    PartialNary.WellDefined (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.wellDefined (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h))

theorem commutative :
    PartialNary.Commutative (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.commutative

theorem idempotent :
    PartialNary.Idempotent (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.idempotent

theorem flexible :
    PartialNary.Flexible (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.flexible

theorem cancellative :
    PartialNary.Cancellative (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.cancellative (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h))

theorem replication_invariant :
    PartialNary.ReplicationInvariant (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.medial

theorem divisible :
    PartialNary.Divisible (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.divisible (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) fun _ _ _ => ⟨⟨Real.exp _, Real.exp_pos _⟩, Real.log_exp _⟩

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_unital (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne

theorem absorbant :
    ¬ PartialNary.Absorbant (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_absorbant (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_nearUnanimity (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_malcev (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne

theorem associative :
    ¬ PartialNary.Associative (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_associative (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne third

theorem preassociative :
    ¬ PartialNary.Preassociative (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_preassociative (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne third

theorem totally_symmetric :
    ¬ PartialNary.TotallySymmetric (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_totallySymmetric (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne third

theorem conservative :
    ¬ PartialNary.Conservative (Odbas.Mean.of (fun x => Real.log x.1 : {x : ℝ // 0 < x} → ℝ)) :=
  Mean.not_conservative (fun a b h => Subtype.ext (Real.log_injOn_pos a.2 b.2 h)) ne third

end nary.real_positive.mean_geometric
