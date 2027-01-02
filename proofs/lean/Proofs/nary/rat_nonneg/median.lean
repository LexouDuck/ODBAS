import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.NNRat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Median

/-! (ℚ⁺, median) -/

namespace nary.rat_nonneg.median
open Odbas

private def numbers (k : Fin 13) : ℚ≥0 := (k.1 : ℚ≥0)
private theorem apart (k : Fin 13) : ((↑) : ℚ≥0 → ℚ) (numbers k) = 0 + 1 * k.1 := by simp [numbers]
private abbrev evenly := Median.evenly _ _ (by norm_num) apart

theorem closed : PartialNary.Closed (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.closed fun a b =>
    ⟨⟨(a.1 + b.1) / 2, div_nonneg (add_nonneg a.2 b.2) zero_le_two⟩, by show a.1 + b.1 = 2 * ((a.1 + b.1) / 2); ring⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.wellDefined NNRat.coe_injective

theorem commutative : PartialNary.Commutative (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.flexible

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.replicationInvariant

theorem near_unanimity : PartialNary.NearUnanimity (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.nearUnanimity

theorem associative : ¬ PartialNary.Associative (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_associative evenly.1 evenly.2.1 evenly.2.2

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_totallySymmetric evenly.1 evenly.2.1 evenly.2.2

theorem malcev : ¬ PartialNary.Malcev (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_malcev evenly.1 evenly.2.1 evenly.2.2

theorem barycentrically_associative :
    ¬ PartialNary.BarycentricallyAssociative (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_barycentricallyAssociative evenly.1 evenly.2.1 evenly.2.2

theorem medial : ¬ PartialNary.Medial (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_medial evenly.1 evenly.2.1 evenly.2.2

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_cancellative evenly.1 evenly.2.1 evenly.2.2

theorem divisible : ¬ PartialNary.Divisible (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_divisible evenly.1 evenly.2.1 evenly.2.2

theorem unital : ¬ PartialNary.Unital (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_unital NNRat.coe_injective evenly.1 evenly.2.1 evenly.2.2

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_absorbant NNRat.coe_injective evenly.1 evenly.2.1 evenly.2.2

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_preassociative NNRat.coe_injective evenly.1 evenly.2.1 evenly.2.2

theorem conservative : ¬ PartialNary.Conservative (Odbas.Median.of ((↑) : ℚ≥0 → ℚ)) :=
  Median.not_conservative NNRat.coe_injective evenly.1 evenly.2.1 evenly.2.2

end nary.rat_nonneg.median
