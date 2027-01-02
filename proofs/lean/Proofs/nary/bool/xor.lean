import Odbas
import Odbas.Lists

/-! (𝔹, ⊻) -/

namespace nary.bool.xor
open Odbas

private theorem folds : Lists.Folds (List.foldr Bool.xor false) Bool.xor false :=
  Lists.folds (by decide) (by decide) (by decide)

theorem closed : Nary.Closed (List.foldr Bool.xor false) :=
  Lists.closed folds

theorem well_defined : Nary.WellDefined (List.foldr Bool.xor false) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (List.foldr Bool.xor false) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (List.foldr Bool.xor false) :=
  Lists.commutative folds

theorem unital : Nary.Unital (List.foldr Bool.xor false) :=
  Lists.unital folds

theorem inversible : Nary.Inversible (List.foldr Bool.xor false) :=
  Lists.inversible folds (by decide)

theorem cancellative : Nary.Cancellative (List.foldr Bool.xor false) :=
  Lists.cancellative folds (by decide)

theorem absorbant : ¬ Nary.Absorbant (List.foldr Bool.xor false) :=
  Lists.not_absorbant folds (by decide)

theorem idempotent : ¬ Nary.Idempotent (List.foldr Bool.xor false) :=
  Lists.not_idempotent folds (a := true) (by decide)

theorem anticommutative : Nary.Anticommutative (List.foldr Bool.xor false) :=
  Lists.anticommutative folds (by decide)

theorem malcev : Nary.Malcev (List.foldr Bool.xor false) :=
  Lists.malcev folds (by decide)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.foldr Bool.xor false) :=
  Lists.not_nearUnanimity folds (a := true) (b := false) (by decide)

theorem replication_invariant : ¬ Nary.ReplicationInvariant (List.foldr Bool.xor false) :=
  Lists.not_replicationInvariant folds (a := true) (by decide)

end nary.bool.xor
