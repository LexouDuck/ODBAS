import Odbas
import Odbas.IntLists

/-! (ℤ, gcd) -/

namespace nary.int.gcd
open Odbas

private theorem folds : Lists.Folds (List.foldr Nat.gcd 0) Nat.gcd 0 :=
  Lists.folds Nat.gcd_assoc Nat.gcd_comm Nat.gcd_zero_right

theorem closed : Nary.Closed (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.closed

theorem well_defined : Nary.WellDefined (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.wellDefined

theorem associative : Nary.Associative (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.associative folds

theorem commutative : Nary.Commutative (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.commutative folds

theorem unital : ¬ Nary.Unital (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.not_unital

theorem idempotent : ¬ Nary.Idempotent (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.not_idempotent

theorem near_unanimity : ¬ Nary.NearUnanimity (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.not_nearUnanimity

theorem malcev : ¬ Nary.Malcev (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.not_malcev

theorem cancellative : ¬ Nary.Cancellative (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.not_cancellative

theorem absorbant : Nary.Absorbant (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.absorbant folds (z := 1) Nat.gcd_one_left

theorem totally_symmetric : Nary.TotallySymmetric (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.totallySymmetric folds Nat.gcd_self

theorem barycentrically_associative :
    Nary.BarycentricallyAssociative (Odbas.IntLists.of (List.foldr Nat.gcd 0)) :=
  IntLists.barycentricallyAssociative folds Nat.gcd_self

end nary.int.gcd
