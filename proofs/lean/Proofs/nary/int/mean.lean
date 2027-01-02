import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℤ, mean) -/

namespace nary.int.mean
open Odbas

theorem closed : ¬ PartialNary.Closed (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  fun h => by
  obtain ⟨c, e⟩ := h [0, 1] (List.cons_ne_nil _ _)
  have e := Mean.two.mp e
  have : c * 2 = 0 + 1 := by exact_mod_cast e
  omega

private theorem ne : (0 : ℤ) ≠ (3 : ℤ) := by norm_num
private theorem third : ((↑) : ℤ → ℚ) (2 : ℤ) * 3 = ((↑) : ℤ → ℚ) (0 : ℤ) + 2 * ((↑) : ℤ → ℚ) (3 : ℤ) := by norm_num

theorem well_defined : PartialNary.WellDefined (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.wellDefined Int.cast_injective

theorem commutative : PartialNary.Commutative (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.idempotent

theorem cyclic : PartialNary.Cyclic (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.cyclic

theorem flexible : PartialNary.Flexible (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.flexible

theorem cancellative : PartialNary.Cancellative (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.cancellative Int.cast_injective

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.medial

theorem divisible : PartialNary.Divisible (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.divisible Int.cast_injective fun l m b => ⟨b * (l.length + 1 + m.length) - l.sum - m.sum, by push_cast; rfl⟩

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_unital Int.cast_injective ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_absorbant Int.cast_injective ne

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_nearUnanimity Int.cast_injective ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_malcev Int.cast_injective ne

theorem inversible : ¬ PartialNary.Inversible (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_inversible Int.cast_injective ne

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_anticommutative Int.cast_injective ne

theorem conical : ¬ PartialNary.Conical (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_conical Int.cast_injective ne

theorem associative : ¬ PartialNary.Associative (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_associative Int.cast_injective ne third

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_preassociative Int.cast_injective ne third

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_totallySymmetric Int.cast_injective ne third

theorem conservative : ¬ PartialNary.Conservative (Odbas.Mean.of ((↑) : ℤ → ℚ)) :=
  Mean.not_conservative Int.cast_injective ne third

end nary.int.mean
