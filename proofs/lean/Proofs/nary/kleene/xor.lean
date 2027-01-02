import Odbas
import Odbas.Lists

/-! (K₃, ⊻) -/

namespace nary.kleene.xor
open Odbas

private theorem folds : Lists.Folds (List.foldr Odbas.Kleene.xor .F) Kleene.xor .F :=
  Lists.folds (by decide) (by decide) (by decide)

theorem closed : Nary.Closed (List.foldr Odbas.Kleene.xor .F) :=
  Lists.closed folds

theorem well_defined : Nary.WellDefined (List.foldr Odbas.Kleene.xor .F) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (List.foldr Odbas.Kleene.xor .F) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (List.foldr Odbas.Kleene.xor .F) :=
  Lists.commutative folds

theorem unital : Nary.Unital (List.foldr Odbas.Kleene.xor .F) :=
  Lists.unital folds

theorem inversible : ¬ Nary.Inversible (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_inversible folds (a := .U) (by decide)

theorem cancellative : ¬ Nary.Cancellative (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_cancellative folds (a := .U) (b := .T) (c := .F) rfl (by decide)

theorem absorbant : Nary.Absorbant (List.foldr Odbas.Kleene.xor .F) :=
  Lists.absorbant folds (z := .U) (by decide)

theorem idempotent : ¬ Nary.Idempotent (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_idempotent folds (a := .T) (by decide)

theorem anticommutative : ¬ Nary.Anticommutative (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_anticommutative folds (a := .U) (b := .U) (by decide)

theorem conical : ¬ Nary.Conical (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_conical folds (a := .T) (b := .T) rfl (by decide)

theorem malcev : ¬ Nary.Malcev (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_malcev folds (a := .U) (b := .F) (by decide)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_nearUnanimity folds (a := .T) (b := .F) (by decide)

theorem replication_invariant : ¬ Nary.ReplicationInvariant (List.foldr Odbas.Kleene.xor .F) :=
  Lists.not_replicationInvariant folds (a := .T) (by decide)

end nary.kleene.xor
