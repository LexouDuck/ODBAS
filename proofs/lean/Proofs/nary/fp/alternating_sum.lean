import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Alternating
import Odbas.Finite

/-! (𝔽ₚ, ∑±) -/

namespace nary.fp.alternating_sum
open Odbas

theorem closed :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Closed (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.closed

theorem well_defined :
    ∀ (p : ℕ) [Fact p.Prime], Nary.WellDefined (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.wellDefined

theorem cancellative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Cancellative (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.cancellative

theorem divisible :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Divisible (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.divisible

theorem malcev :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Malcev (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.malcev

theorem medial :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Medial (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.medial

theorem absorbant :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.Absorbant (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.not_absorbant one_ne_zero

theorem idempotent :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.Idempotent (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.not_idempotent one_ne_zero

theorem replication_invariant :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.ReplicationInvariant (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.not_replicationInvariant one_ne_zero

theorem near_unanimity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.NearUnanimity (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.not_nearUnanimity one_ne_zero

theorem barycentrically_associative :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.BarycentricallyAssociative (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.not_barycentricallyAssociative one_ne_zero

theorem totally_symmetric :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.TotallySymmetric (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.not_totallySymmetric one_ne_zero

theorem conservative :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.Conservative (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun _ _ => Alternating.not_conservative one_ne_zero

theorem commutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Commutative (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_commutative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem cyclic :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Cyclic (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_cyclic (a := (1 : ZMod 3)) (by decide) (h 3)

theorem unital :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Unital (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_unital (a := (1 : ZMod 3)) (by decide) (h 3)

theorem inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Inversible (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_inversible (a := (1 : ZMod 3)) (by decide) (h 3)

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Anticommutative (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_anticommutative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem conical :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Conical (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_conical (a := (1 : ZMod 3)) (by decide) (h 3)

theorem associative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Associative (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_associative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem preassociative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Preassociative (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_preassociative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem flexible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Flexible (Odbas.Alternating.sum : List (ZMod p) → ZMod p) :=
  fun h => Alternating.not_flexible (a := (1 : ZMod 3)) (by decide) (h 3)

end nary.fp.alternating_sum
