import Odbas
import Mathlib.Algebra.Order.Ring.Nat
import Odbas.Flatten

/-! (Σₙ*, concat) -/

namespace nary.string_n.concat
open Odbas

theorem closed :
    ∀ (n : ℕ) [NeZero n], Nary.Closed (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.closed

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.wellDefined

theorem associative :
    ∀ (n : ℕ) [NeZero n], Nary.Associative (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.associative

theorem unital :
    ∀ (n : ℕ) [NeZero n], Nary.Unital (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.unital

theorem cancellative :
    ∀ (n : ℕ) [NeZero n], Nary.Cancellative (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.cancellative

theorem conical :
    ∀ (n : ℕ) [NeZero n], Nary.Conical (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.conical

theorem absorbant :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Absorbant (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.not_absorbant 0

theorem idempotent :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Idempotent (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.not_idempotent 0

theorem replication_invariant :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.ReplicationInvariant (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.not_replicationInvariant 0

theorem anticommutative :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Anticommutative (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.not_anticommutative 0

theorem inversible :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Inversible (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.not_inversible 0

theorem near_unanimity :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.NearUnanimity (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.not_nearUnanimity 0

theorem malcev :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Malcev (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun _ _ => Flatten.not_malcev 0

theorem commutative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Commutative (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun h => Flatten.not_commutative (a := (0 : Fin 2)) (b := 1) (by decide) (h 2)

theorem medial :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Medial (List.flatten : List (List (Fin n)) → List (Fin n)) :=
  fun h => Flatten.not_medial (a := (0 : Fin 2)) (b := 1) (by decide) (h 2)

end nary.string_n.concat
