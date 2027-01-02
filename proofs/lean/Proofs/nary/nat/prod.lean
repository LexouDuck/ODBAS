import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℕ, ∏) -/

namespace nary.nat.prod
open Odbas

private theorem folds : Lists.Folds (List.prod : List (ℕ) → ℕ) (· * ·) 1 :=
  ⟨List.prod_nil, fun _ _ => List.prod_cons, mul_assoc, mul_comm, mul_one⟩

theorem closed : Nary.Closed (List.prod : List ℕ → ℕ) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.prod : List ℕ → ℕ) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.prod : List ℕ → ℕ) := Lists.associative folds

theorem commutative : Nary.Commutative (List.prod : List ℕ → ℕ) := Lists.commutative folds

theorem unital : Nary.Unital (List.prod : List ℕ → ℕ) := Lists.unital folds

theorem absorbant : Nary.Absorbant (List.prod : List ℕ → ℕ) := Lists.absorbant folds zero_mul

theorem cancellative : ¬ Nary.Cancellative (List.prod : List ℕ → ℕ) :=
  Lists.not_cancellative folds (a := (0 : ℕ)) (b := 0) (c := 1) (by norm_num) (by norm_num)

theorem inversible : ¬ Nary.Inversible (List.prod : List ℕ → ℕ) :=
  Lists.not_inversible folds (a := (0 : ℕ)) (fun b => by rw [zero_mul]; exact zero_ne_one)

theorem idempotent : ¬ Nary.Idempotent (List.prod : List ℕ → ℕ) :=
  Lists.not_idempotent folds (a := (2 : ℕ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (List.prod : List ℕ → ℕ) :=
  Lists.not_anticommutative folds (a := (0 : ℕ)) (b := 0) (by norm_num)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.prod : List ℕ → ℕ) :=
  Lists.not_nearUnanimity folds (a := (1 : ℕ)) (b := 0) (by norm_num)

theorem malcev : ¬ Nary.Malcev (List.prod : List ℕ → ℕ) :=
  Lists.not_malcev folds (a := (0 : ℕ)) (b := 1) (by norm_num)

theorem conical : Nary.Conical (List.prod : List ℕ → ℕ) :=
  Lists.conical folds fun _ _ h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩

end nary.nat.prod
