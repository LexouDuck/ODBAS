import Mathlib.Data.Fintype.EquivFin
import Odbas
import Odbas.Flatten

/-! (Σ_∞*, concat) -/

namespace nary.string_inf.concat
open Odbas

theorem closed : ∀ (A : Type) [Infinite A], Nary.Closed (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.closed

theorem well_defined :
    ∀ (A : Type) [Infinite A], Nary.WellDefined (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.wellDefined

theorem associative :
    ∀ (A : Type) [Infinite A], Nary.Associative (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.associative

theorem unital : ∀ (A : Type) [Infinite A], Nary.Unital (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.unital

theorem cancellative :
    ∀ (A : Type) [Infinite A], Nary.Cancellative (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.cancellative

theorem conical : ∀ (A : Type) [Infinite A], Nary.Conical (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.conical

theorem absorbant :
    ∀ (A : Type) [Infinite A], ¬ Nary.Absorbant (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_absorbant (Infinite.natEmbedding A 0)

theorem idempotent :
    ∀ (A : Type) [Infinite A], ¬ Nary.Idempotent (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_idempotent (Infinite.natEmbedding A 0)

theorem replication_invariant :
    ∀ (A : Type) [Infinite A], ¬ Nary.ReplicationInvariant (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_replicationInvariant (Infinite.natEmbedding A 0)

theorem anticommutative :
    ∀ (A : Type) [Infinite A], ¬ Nary.Anticommutative (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_anticommutative (Infinite.natEmbedding A 0)

theorem inversible :
    ∀ (A : Type) [Infinite A], ¬ Nary.Inversible (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_inversible (Infinite.natEmbedding A 0)

theorem near_unanimity :
    ∀ (A : Type) [Infinite A], ¬ Nary.NearUnanimity (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_nearUnanimity (Infinite.natEmbedding A 0)

theorem malcev : ∀ (A : Type) [Infinite A], ¬ Nary.Malcev (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_malcev (Infinite.natEmbedding A 0)

theorem commutative :
    ∀ (A : Type) [Infinite A], ¬ Nary.Commutative (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_commutative (fun h => absurd ((Infinite.natEmbedding A).injective h) (by decide : (0 : ℕ) ≠ 1))

theorem medial : ∀ (A : Type) [Infinite A], ¬ Nary.Medial (List.flatten : List (List A) → List A) :=
  fun A _ => Flatten.not_medial (fun h => absurd ((Infinite.natEmbedding A).injective h) (by decide : (0 : ℕ) ≠ 1))

end nary.string_inf.concat
