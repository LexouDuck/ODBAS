import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Median

/-! (ℝ, median) -/

namespace nary.real.median
open Odbas

private noncomputable def numbers (k : Fin 13) : ℝ := (k.1 : ℝ)
private theorem apart (k : Fin 13) : (id : ℝ → ℝ) (numbers k) = 0 + 1 * k.1 := by simp [numbers]
private abbrev evenly := Median.evenly _ _ (by norm_num) apart

theorem closed : PartialNary.Closed (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.closed fun a b => ⟨(a + b) / 2, by show a + b = 2 * ((a + b) / 2); ring⟩

theorem well_defined : PartialNary.WellDefined (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.wellDefined Function.injective_id

theorem commutative : PartialNary.Commutative (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.flexible

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.replicationInvariant

theorem near_unanimity : PartialNary.NearUnanimity (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.nearUnanimity

theorem associative : ¬ PartialNary.Associative (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_associative evenly.1 evenly.2.1 evenly.2.2

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_totallySymmetric evenly.1 evenly.2.1 evenly.2.2

theorem malcev : ¬ PartialNary.Malcev (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_malcev evenly.1 evenly.2.1 evenly.2.2

theorem barycentrically_associative :
    ¬ PartialNary.BarycentricallyAssociative (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_barycentricallyAssociative evenly.1 evenly.2.1 evenly.2.2

theorem medial : ¬ PartialNary.Medial (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_medial evenly.1 evenly.2.1 evenly.2.2

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_cancellative evenly.1 evenly.2.1 evenly.2.2

theorem divisible : ¬ PartialNary.Divisible (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_divisible evenly.1 evenly.2.1 evenly.2.2

theorem unital : ¬ PartialNary.Unital (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_unital Function.injective_id evenly.1 evenly.2.1 evenly.2.2

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_absorbant Function.injective_id evenly.1 evenly.2.1 evenly.2.2

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_preassociative Function.injective_id evenly.1 evenly.2.1 evenly.2.2

theorem conservative : ¬ PartialNary.Conservative (Odbas.Median.of (id : ℝ → ℝ)) :=
  Median.not_conservative Function.injective_id evenly.1 evenly.2.1 evenly.2.2

end nary.real.median
