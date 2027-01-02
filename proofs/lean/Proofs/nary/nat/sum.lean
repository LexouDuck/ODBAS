import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℕ, ∑) -/

namespace nary.nat.sum
open Odbas

private theorem folds : Lists.Folds (List.sum : List (ℕ) → ℕ) (· + ·) 0 :=
  ⟨List.sum_nil, fun _ _ => List.sum_cons, add_assoc, add_comm, add_zero⟩

theorem closed : Nary.Closed (List.sum : List ℕ → ℕ) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.sum : List ℕ → ℕ) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.sum : List ℕ → ℕ) := Lists.associative folds

theorem commutative : Nary.Commutative (List.sum : List ℕ → ℕ) := Lists.commutative folds

theorem unital : Nary.Unital (List.sum : List ℕ → ℕ) := Lists.unital folds

theorem cancellative : Nary.Cancellative (List.sum : List ℕ → ℕ) :=
  Lists.cancellative folds (fun _ _ _ => add_left_cancel)

theorem absorbant : ¬ Nary.Absorbant (List.sum : List ℕ → ℕ) :=
  Lists.not_absorbant folds (fun z => ⟨1, by exact fun h => one_ne_zero (left_eq_add.mp h.symm)⟩)

theorem idempotent : ¬ Nary.Idempotent (List.sum : List ℕ → ℕ) :=
  Lists.not_idempotent folds (a := (1 : ℕ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (List.sum : List ℕ → ℕ) :=
  Lists.not_anticommutative folds (a := (1 : ℕ)) (b := 1) (by norm_num)

theorem inversible : ¬ Nary.Inversible (List.sum : List ℕ → ℕ) :=
  Lists.not_inversible folds (a := (1 : ℕ)) (fun b h => by omega)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.sum : List ℕ → ℕ) :=
  Lists.not_nearUnanimity folds (a := (1 : ℕ)) (b := 0) (by norm_num)

theorem malcev : ¬ Nary.Malcev (List.sum : List ℕ → ℕ) :=
  Lists.not_malcev folds (a := (1 : ℕ)) (b := 0) (by norm_num)

theorem conical : Nary.Conical (List.sum : List ℕ → ℕ) :=
  Lists.conical folds fun _ _ h => by omega

end nary.nat.sum
