import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Median

/-! (ℝ⁺, median) -/

namespace nary.real_nonneg.median
open Odbas

private noncomputable def numbers (k : Fin 13) : NNReal := (k.1 : NNReal)
private theorem apart (k : Fin 13) : ((↑) : NNReal → ℝ) (numbers k) = 0 + 1 * k.1 := by simp [numbers]
private abbrev evenly := Median.evenly _ _ (by norm_num) apart

theorem closed : PartialNary.Closed (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.closed fun a b =>
    ⟨⟨(a.1 + b.1) / 2, div_nonneg (add_nonneg a.2 b.2) zero_le_two⟩, by show a.1 + b.1 = 2 * ((a.1 + b.1) / 2); ring⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.wellDefined NNReal.coe_injective

theorem commutative : PartialNary.Commutative (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.flexible

theorem replication_invariant :
    PartialNary.ReplicationInvariant (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.replicationInvariant

theorem near_unanimity : PartialNary.NearUnanimity (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.nearUnanimity

theorem associative : ¬ PartialNary.Associative (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_associative evenly.1 evenly.2.1 evenly.2.2

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_totallySymmetric evenly.1 evenly.2.1 evenly.2.2

theorem malcev : ¬ PartialNary.Malcev (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_malcev evenly.1 evenly.2.1 evenly.2.2

theorem barycentrically_associative :
    ¬ PartialNary.BarycentricallyAssociative (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_barycentricallyAssociative evenly.1 evenly.2.1 evenly.2.2

theorem medial : ¬ PartialNary.Medial (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_medial evenly.1 evenly.2.1 evenly.2.2

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_cancellative evenly.1 evenly.2.1 evenly.2.2

theorem divisible : ¬ PartialNary.Divisible (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_divisible evenly.1 evenly.2.1 evenly.2.2

theorem unital : ¬ PartialNary.Unital (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_unital NNReal.coe_injective evenly.1 evenly.2.1 evenly.2.2

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_absorbant NNReal.coe_injective evenly.1 evenly.2.1 evenly.2.2

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_preassociative NNReal.coe_injective evenly.1 evenly.2.1 evenly.2.2

theorem conservative : ¬ PartialNary.Conservative (Odbas.Median.of ((↑) : NNReal → ℝ)) :=
  Median.not_conservative NNReal.coe_injective evenly.1 evenly.2.1 evenly.2.2

end nary.real_nonneg.median
