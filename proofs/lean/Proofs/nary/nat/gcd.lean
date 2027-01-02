import Odbas
import Odbas.Lists

/-! (ℕ, gcd) -/

namespace nary.nat.gcd
open Odbas

private theorem folds : Lists.Folds (List.foldr Nat.gcd 0) Nat.gcd 0 :=
  Lists.folds Nat.gcd_assoc Nat.gcd_comm Nat.gcd_zero_right

theorem closed : Nary.Closed (List.foldr Nat.gcd 0) :=
  Lists.closed folds

theorem well_defined : Nary.WellDefined (List.foldr Nat.gcd 0) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (List.foldr Nat.gcd 0) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (List.foldr Nat.gcd 0) :=
  Lists.commutative folds

theorem unital : Nary.Unital (List.foldr Nat.gcd 0) :=
  Lists.unital folds

theorem idempotent : Nary.Idempotent (List.foldr Nat.gcd 0) :=
  Lists.idempotent folds Nat.gcd_self

theorem inversible : ¬ Nary.Inversible (List.foldr Nat.gcd 0) :=
  Lists.not_inversible folds (a := 1) fun b h => by rw [Nat.gcd_one_left] at h; exact absurd h (by decide)

theorem cancellative : ¬ Nary.Cancellative (List.foldr Nat.gcd 0) :=
  Lists.not_cancellative folds (a := 1) (b := 1) (c := 0) (by decide) (by decide)

theorem absorbant : Nary.Absorbant (List.foldr Nat.gcd 0) :=
  Lists.absorbant folds Nat.gcd_one_left

theorem anticommutative : ¬ Nary.Anticommutative (List.foldr Nat.gcd 0) :=
  Lists.not_anticommutative folds (a := 1) (b := 1) (by decide)

theorem conservative : ¬ Nary.Conservative (List.foldr Nat.gcd 0) :=
  Lists.not_conservative folds (a := 2) (b := 3) (by decide) (by decide)

theorem conical : Nary.Conical (List.foldr Nat.gcd 0) :=
  Lists.conical folds fun _ _ => Nat.gcd_eq_zero_iff.mp

theorem malcev : ¬ Nary.Malcev (List.foldr Nat.gcd 0) :=
  Lists.not_malcev folds (a := 1) (b := 0) (by decide)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.foldr Nat.gcd 0) :=
  Lists.not_nearUnanimity folds (a := 0) (b := 1) (by decide)

end nary.nat.gcd
