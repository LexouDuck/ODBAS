import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Alternating

/-! (ℤ/nℤ, ∑±) -/

namespace nary.zmod.alternating_sum
open Odbas

theorem closed : ∀ (n : ℕ) [NeZero n], Nary.Closed (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Alternating.closed

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Alternating.wellDefined

theorem cancellative :
    ∀ (n : ℕ) [NeZero n], Nary.Cancellative (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Alternating.cancellative

theorem divisible :
    ∀ (n : ℕ) [NeZero n], Nary.Divisible (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Alternating.divisible

theorem malcev : ∀ (n : ℕ) [NeZero n], Nary.Malcev (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Alternating.malcev

theorem medial : ∀ (n : ℕ) [NeZero n], Nary.Medial (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Alternating.medial

theorem absorbant :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Absorbant (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_absorbant (a := (1 : ZMod 3)) (by decide) (h 3)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Idempotent (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_idempotent (a := (1 : ZMod 3)) (by decide) (h 3)

theorem replication_invariant :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.ReplicationInvariant (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_replicationInvariant (a := (1 : ZMod 3)) (by decide) (h 3)

theorem near_unanimity :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.NearUnanimity (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_nearUnanimity (a := (1 : ZMod 3)) (by decide) (h 3)

theorem barycentrically_associative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.BarycentricallyAssociative (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_barycentricallyAssociative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem totally_symmetric :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.TotallySymmetric (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_totallySymmetric (a := (1 : ZMod 3)) (by decide) (h 3)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Conservative (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_conservative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Commutative (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_commutative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem cyclic :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Cyclic (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_cyclic (a := (1 : ZMod 3)) (by decide) (h 3)

theorem unital :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Unital (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_unital (a := (1 : ZMod 3)) (by decide) (h 3)

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Inversible (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_inversible (a := (1 : ZMod 3)) (by decide) (h 3)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Anticommutative (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_anticommutative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem conical :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Conical (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_conical (a := (1 : ZMod 3)) (by decide) (h 3)

theorem associative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Associative (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_associative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem preassociative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Preassociative (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_preassociative (a := (1 : ZMod 3)) (by decide) (h 3)

theorem flexible :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Flexible (Odbas.Alternating.sum : List (ZMod n) → ZMod n) :=
  fun h => Alternating.not_flexible (a := (1 : ZMod 3)) (by decide) (h 3)

end nary.zmod.alternating_sum
