import Odbas
import Odbas.IntLists

/-! (ℤ, lcm) -/

namespace nary.int.lcm
open Odbas

private theorem folds : Lists.Folds (List.foldr Nat.lcm 1) Nat.lcm 1 :=
  Lists.folds Nat.lcm_assoc Nat.lcm_comm Nat.lcm_one_right

theorem closed : Nary.Closed (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.closed

theorem well_defined : Nary.WellDefined (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.wellDefined

theorem associative : Nary.Associative (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.associative folds

theorem commutative : Nary.Commutative (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.commutative folds

theorem unital : ¬ Nary.Unital (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.not_unital

theorem idempotent : ¬ Nary.Idempotent (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.not_idempotent

theorem near_unanimity : ¬ Nary.NearUnanimity (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.not_nearUnanimity

theorem malcev : ¬ Nary.Malcev (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.not_malcev

theorem cancellative : ¬ Nary.Cancellative (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.not_cancellative

theorem absorbant : Nary.Absorbant (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.absorbant folds (z := 0) Nat.lcm_zero_left

theorem totally_symmetric : Nary.TotallySymmetric (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.totallySymmetric folds Nat.lcm_self

theorem barycentrically_associative :
    Nary.BarycentricallyAssociative (Odbas.IntLists.of (List.foldr Nat.lcm 1)) :=
  IntLists.barycentricallyAssociative folds Nat.lcm_self

end nary.int.lcm
