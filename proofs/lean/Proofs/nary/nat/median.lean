import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Odbas
import Odbas.Median

/-! (ℕ, median) -/

namespace nary.nat.median
open Odbas

theorem closed : ¬ PartialNary.Closed (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  fun h => by
  obtain ⟨c, e⟩ := h [0, 1] (List.cons_ne_nil _ _)
  have e := Median.two.mp e
  have : 0 + 1 = 2 * c := by exact_mod_cast e
  omega

private def numbers (k : Fin 13) : ℕ := (k.1 : ℕ)
private theorem apart (k : Fin 13) : ((↑) : ℕ → ℚ) (numbers k) = 0 + 1 * k.1 := by simp [numbers]
private abbrev evenly := Median.evenly _ _ (by norm_num) apart

theorem well_defined : PartialNary.WellDefined (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.wellDefined Nat.cast_injective

theorem commutative : PartialNary.Commutative (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.idempotent

theorem flexible : PartialNary.Flexible (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.flexible

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.replicationInvariant

theorem near_unanimity : PartialNary.NearUnanimity (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.nearUnanimity

theorem cyclic : PartialNary.Cyclic (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.cyclic

theorem associative : ¬ PartialNary.Associative (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_associative evenly.1 evenly.2.1 evenly.2.2

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_totallySymmetric evenly.1 evenly.2.1 evenly.2.2

theorem malcev : ¬ PartialNary.Malcev (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_malcev evenly.1 evenly.2.1 evenly.2.2

theorem barycentrically_associative :
    ¬ PartialNary.BarycentricallyAssociative (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_barycentricallyAssociative evenly.1 evenly.2.1 evenly.2.2

theorem medial : ¬ PartialNary.Medial (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_medial evenly.1 evenly.2.1 evenly.2.2

theorem cancellative : ¬ PartialNary.Cancellative (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_cancellative evenly.1 evenly.2.1 evenly.2.2

theorem divisible : ¬ PartialNary.Divisible (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_divisible evenly.1 evenly.2.1 evenly.2.2

theorem unital : ¬ PartialNary.Unital (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_unital Nat.cast_injective evenly.1 evenly.2.1 evenly.2.2

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_absorbant Nat.cast_injective evenly.1 evenly.2.1 evenly.2.2

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_preassociative Nat.cast_injective evenly.1 evenly.2.1 evenly.2.2

theorem conservative : ¬ PartialNary.Conservative (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_conservative Nat.cast_injective evenly.1 evenly.2.1 evenly.2.2

theorem inversible : ¬ PartialNary.Inversible (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_inversible Nat.cast_injective evenly.1 evenly.2.1 evenly.2.2

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_anticommutative Nat.cast_injective evenly.1 evenly.2.1 evenly.2.2

theorem conical : ¬ PartialNary.Conical (Odbas.Median.of ((↑) : ℕ → ℚ)) :=
  Median.not_conical Nat.cast_injective evenly.1 evenly.2.1 evenly.2.2

end nary.nat.median
