import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Mean

/-! (ℕ, mean) -/

namespace nary.nat.mean
open Odbas

theorem closed : ¬ PartialNary.Closed (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  fun h => by
  obtain ⟨c, e⟩ := h [0, 1] (List.cons_ne_nil _ _)
  have e := Mean.two.mp e
  have : c * 2 = 0 + 1 := by exact_mod_cast e
  omega

private theorem ne : (0 : ℕ) ≠ (3 : ℕ) := by norm_num
private theorem third : ((↑) : ℕ → ℚ) (2 : ℕ) * 3 = ((↑) : ℕ → ℚ) (0 : ℕ) + 2 * ((↑) : ℕ → ℚ) (3 : ℕ) := by norm_num

theorem well_defined : PartialNary.WellDefined (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.wellDefined Nat.cast_injective

theorem commutative : PartialNary.Commutative (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.commutative

theorem idempotent : PartialNary.Idempotent (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.idempotent

theorem cyclic : PartialNary.Cyclic (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.cyclic

theorem flexible : PartialNary.Flexible (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.flexible

theorem cancellative : PartialNary.Cancellative (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.cancellative Nat.cast_injective

theorem replication_invariant : PartialNary.ReplicationInvariant (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.replicationInvariant

theorem barycentrically_associative :
    PartialNary.BarycentricallyAssociative (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.barycentricallyAssociative

theorem medial : PartialNary.Medial (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.medial

theorem divisible : ¬ PartialNary.Divisible (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_divisible Nat.cast_injective (a := (1 : ℕ)) (b := (0 : ℕ)) fun x h => by
    have h : (x : ℚ) = 2 * ((0 : ℕ) : ℚ) - ((1 : ℕ) : ℚ) := h
    have p : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    rw [h] at p; norm_num at p

theorem unital : ¬ PartialNary.Unital (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_unital Nat.cast_injective ne

theorem absorbant : ¬ PartialNary.Absorbant (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_absorbant Nat.cast_injective ne

theorem near_unanimity : ¬ PartialNary.NearUnanimity (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_nearUnanimity Nat.cast_injective ne

theorem malcev : ¬ PartialNary.Malcev (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_malcev Nat.cast_injective ne

theorem inversible : ¬ PartialNary.Inversible (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_inversible Nat.cast_injective ne

theorem anticommutative : ¬ PartialNary.Anticommutative (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_anticommutative Nat.cast_injective ne

theorem conical : ¬ PartialNary.Conical (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_conical Nat.cast_injective ne

theorem associative : ¬ PartialNary.Associative (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_associative Nat.cast_injective ne third

theorem preassociative : ¬ PartialNary.Preassociative (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_preassociative Nat.cast_injective ne third

theorem totally_symmetric : ¬ PartialNary.TotallySymmetric (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_totallySymmetric Nat.cast_injective ne third

theorem conservative : ¬ PartialNary.Conservative (Odbas.Mean.of ((↑) : ℕ → ℚ)) :=
  Mean.not_conservative Nat.cast_injective ne third

end nary.nat.mean
