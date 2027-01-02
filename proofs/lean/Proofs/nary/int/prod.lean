import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℤ, ∏) -/

namespace nary.int.prod
open Odbas

private theorem folds : Lists.Folds (List.prod : List (ℤ) → ℤ) (· * ·) 1 :=
  ⟨List.prod_nil, fun _ _ => List.prod_cons, mul_assoc, mul_comm, mul_one⟩

theorem closed : Nary.Closed (List.prod : List ℤ → ℤ) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.prod : List ℤ → ℤ) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.prod : List ℤ → ℤ) := Lists.associative folds

theorem commutative : Nary.Commutative (List.prod : List ℤ → ℤ) := Lists.commutative folds

theorem unital : Nary.Unital (List.prod : List ℤ → ℤ) := Lists.unital folds

theorem absorbant : Nary.Absorbant (List.prod : List ℤ → ℤ) := Lists.absorbant folds zero_mul

theorem cancellative : ¬ Nary.Cancellative (List.prod : List ℤ → ℤ) :=
  Lists.not_cancellative folds (a := (0 : ℤ)) (b := 0) (c := 1) (by norm_num) (by norm_num)

theorem inversible : ¬ Nary.Inversible (List.prod : List ℤ → ℤ) :=
  Lists.not_inversible folds (a := (0 : ℤ)) (fun b => by rw [zero_mul]; exact zero_ne_one)

theorem idempotent : ¬ Nary.Idempotent (List.prod : List ℤ → ℤ) :=
  Lists.not_idempotent folds (a := (2 : ℤ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (List.prod : List ℤ → ℤ) :=
  Lists.not_anticommutative folds (a := (0 : ℤ)) (b := 0) (by norm_num)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.prod : List ℤ → ℤ) :=
  Lists.not_nearUnanimity folds (a := (1 : ℤ)) (b := 0) (by norm_num)

theorem malcev : ¬ Nary.Malcev (List.prod : List ℤ → ℤ) :=
  Lists.not_malcev folds (a := (0 : ℤ)) (b := 1) (by norm_num)

theorem conical : ¬ Nary.Conical (List.prod : List ℤ → ℤ) :=
  Lists.not_conical folds (a := (-1 : ℤ)) (b := -1) (by norm_num) (by norm_num)

end nary.int.prod
