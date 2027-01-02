import Mathlib.Data.Nat.Bitwise
import Odbas
import Odbas.Lists

/-! (ℕ, ⨁) -/

namespace nary.nat.bit_xor
open Odbas

private theorem folds : Lists.Folds (List.foldr Nat.xor 0) Nat.xor 0 :=
  Lists.folds Nat.xor_assoc Nat.xor_comm Nat.xor_zero

theorem closed : Nary.Closed (List.foldr Nat.xor 0) :=
  Lists.closed folds

theorem well_defined : Nary.WellDefined (List.foldr Nat.xor 0) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (List.foldr Nat.xor 0) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (List.foldr Nat.xor 0) :=
  Lists.commutative folds

theorem unital : Nary.Unital (List.foldr Nat.xor 0) :=
  Lists.unital folds

theorem inversible : Nary.Inversible (List.foldr Nat.xor 0) :=
  Lists.inversible folds fun a => ⟨a, Nat.xor_self a⟩

theorem cancellative : Nary.Cancellative (List.foldr Nat.xor 0) :=
  Lists.cancellative folds fun a b c h => Nat.xor_right_injective h

theorem absorbant : ¬ Nary.Absorbant (List.foldr Nat.xor 0) :=
  Lists.not_absorbant folds fun z => ⟨1, fun h => absurd (Nat.xor_right_injective (h.trans (Nat.xor_zero z).symm)) (by decide)⟩

theorem idempotent : ¬ Nary.Idempotent (List.foldr Nat.xor 0) :=
  Lists.not_idempotent folds (a := 1) (by decide)

theorem anticommutative : Nary.Anticommutative (List.foldr Nat.xor 0) :=
  Lists.anticommutative folds fun a b => by rw [show Nat.xor b a = Nat.xor a b from Nat.xor_comm b a]; exact Nat.xor_self _

theorem malcev : Nary.Malcev (List.foldr Nat.xor 0) :=
  Lists.malcev folds fun a b => (Nat.xor_assoc a a b).symm.trans
    ((congrArg (Nat.xor · b) (Nat.xor_self a)).trans (Nat.zero_xor b))

theorem near_unanimity : ¬ Nary.NearUnanimity (List.foldr Nat.xor 0) :=
  Lists.not_nearUnanimity folds (a := 1) (b := 0) (by decide)

theorem replication_invariant : ¬ Nary.ReplicationInvariant (List.foldr Nat.xor 0) :=
  Lists.not_replicationInvariant folds (a := 1) (by decide)

end nary.nat.bit_xor
