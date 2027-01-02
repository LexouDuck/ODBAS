import Odbas
import Odbas.Flatten

/-! (Σ₃*, concat) -/

namespace nary.string_3.concat
open Odbas

theorem closed : Nary.Closed (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.closed

theorem well_defined : Nary.WellDefined (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.wellDefined

theorem associative : Nary.Associative (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.associative

theorem unital : Nary.Unital (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.unital

theorem cancellative : Nary.Cancellative (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.cancellative

theorem conical : Nary.Conical (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.conical

theorem absorbant : ¬ Nary.Absorbant (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_absorbant 0

theorem idempotent : ¬ Nary.Idempotent (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_idempotent 0

theorem replication_invariant :
    ¬ Nary.ReplicationInvariant (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_replicationInvariant 0

theorem anticommutative : ¬ Nary.Anticommutative (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_anticommutative 0

theorem inversible : ¬ Nary.Inversible (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_inversible 0

theorem near_unanimity : ¬ Nary.NearUnanimity (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_nearUnanimity 0

theorem malcev : ¬ Nary.Malcev (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_malcev 0

theorem commutative : ¬ Nary.Commutative (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_commutative (a := 0) (b := 1) (by decide)

theorem medial : ¬ Nary.Medial (List.flatten : List (List (Fin 3)) → List (Fin 3)) :=
  Flatten.not_medial (a := 0) (b := 1) (by decide)

end nary.string_3.concat
