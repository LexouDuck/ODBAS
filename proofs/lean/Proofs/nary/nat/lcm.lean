import Odbas
import Odbas.Lists

/-! (ℕ, lcm) -/

namespace nary.nat.lcm
open Odbas

private theorem folds : Lists.Folds (List.foldr Nat.lcm 1) Nat.lcm 1 :=
  Lists.folds Nat.lcm_assoc Nat.lcm_comm Nat.lcm_one_right

theorem closed : Nary.Closed (List.foldr Nat.lcm 1) :=
  Lists.closed folds

theorem well_defined : Nary.WellDefined (List.foldr Nat.lcm 1) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (List.foldr Nat.lcm 1) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (List.foldr Nat.lcm 1) :=
  Lists.commutative folds

theorem unital : Nary.Unital (List.foldr Nat.lcm 1) :=
  Lists.unital folds

theorem idempotent : Nary.Idempotent (List.foldr Nat.lcm 1) :=
  Lists.idempotent folds Nat.lcm_self

theorem inversible : ¬ Nary.Inversible (List.foldr Nat.lcm 1) :=
  Lists.not_inversible folds (a := 0) fun b h => by rw [Nat.lcm_zero_left] at h; exact absurd h (by decide)

theorem cancellative : ¬ Nary.Cancellative (List.foldr Nat.lcm 1) :=
  Lists.not_cancellative folds (a := 0) (b := 0) (c := 1) (by decide) (by decide)

theorem absorbant : Nary.Absorbant (List.foldr Nat.lcm 1) :=
  Lists.absorbant folds Nat.lcm_zero_left

theorem anticommutative : ¬ Nary.Anticommutative (List.foldr Nat.lcm 1) :=
  Lists.not_anticommutative folds (a := 0) (b := 0) (by decide)

theorem conservative : ¬ Nary.Conservative (List.foldr Nat.lcm 1) :=
  Lists.not_conservative folds (a := 2) (b := 3) (by decide) (by decide)

theorem conical : Nary.Conical (List.foldr Nat.lcm 1) :=
  Lists.conical folds fun a b h =>
    ⟨Nat.dvd_one.mp (h ▸ Nat.dvd_lcm_left a b), Nat.dvd_one.mp (h ▸ Nat.dvd_lcm_right a b)⟩

theorem malcev : ¬ Nary.Malcev (List.foldr Nat.lcm 1) :=
  Lists.not_malcev folds (a := 0) (b := 1) (by decide)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.foldr Nat.lcm 1) :=
  Lists.not_nearUnanimity folds (a := 1) (b := 0) (by decide)

end nary.nat.lcm
