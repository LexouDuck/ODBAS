import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Median

/-! (ℚ⁺*, median) -/

namespace nary.rat_positive.median
open Odbas

private def numbers (k : Fin 13) : {x : ℚ // 0 < x} := ⟨k.1 + 1, by positivity⟩
private theorem apart (k : Fin 13) : (Subtype.val : {x : ℚ // 0 < x} → ℚ) (numbers k) = 1 + 1 * k.1 := by simp only [numbers]; ring
private abbrev evenly := Median.evenly _ _ (by norm_num) apart

theorem closed : PartialNary.Closed (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.closed fun a b =>
    ⟨⟨(a.1 + b.1) / 2, div_pos (add_pos a.2 b.2) zero_lt_two⟩, by show a.1 + b.1 = 2 * ((a.1 + b.1) / 2); ring⟩

theorem well_defined :
    PartialNary.WellDefined (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.wellDefined Subtype.val_injective

theorem commutative : PartialNary.Commutative (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.flexible

theorem replication_invariant :
    PartialNary.ReplicationInvariant (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.replicationInvariant

theorem near_unanimity :
    PartialNary.NearUnanimity (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.nearUnanimity

theorem associative :
    ¬ PartialNary.Associative (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_associative evenly.1 evenly.2.1 evenly.2.2

theorem totally_symmetric :
    ¬ PartialNary.TotallySymmetric (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_totallySymmetric evenly.1 evenly.2.1 evenly.2.2

theorem malcev : ¬ PartialNary.Malcev (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_malcev evenly.1 evenly.2.1 evenly.2.2

theorem barycentrically_associative :
    ¬ PartialNary.BarycentricallyAssociative (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_barycentricallyAssociative evenly.1 evenly.2.1 evenly.2.2

theorem medial : ¬ PartialNary.Medial (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_medial evenly.1 evenly.2.1 evenly.2.2

theorem cancellative :
    ¬ PartialNary.Cancellative (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_cancellative evenly.1 evenly.2.1 evenly.2.2

theorem divisible : ¬ PartialNary.Divisible (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_divisible evenly.1 evenly.2.1 evenly.2.2

theorem unital : ¬ PartialNary.Unital (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_unital Subtype.val_injective evenly.1 evenly.2.1 evenly.2.2

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_absorbant Subtype.val_injective evenly.1 evenly.2.1 evenly.2.2

theorem preassociative :
    ¬ PartialNary.Preassociative (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_preassociative Subtype.val_injective evenly.1 evenly.2.1 evenly.2.2

theorem conservative :
    ¬ PartialNary.Conservative (Odbas.Median.of (Subtype.val : {x : ℚ // 0 < x} → ℚ)) :=
  Median.not_conservative Subtype.val_injective evenly.1 evenly.2.1 evenly.2.2

end nary.rat_positive.median
