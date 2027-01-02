import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℂ, ∏) -/

namespace nary.complex.prod
open Odbas

private theorem folds : Lists.Folds (List.prod : List (ℂ) → ℂ) (· * ·) 1 :=
  ⟨List.prod_nil, fun _ _ => List.prod_cons, mul_assoc, mul_comm, mul_one⟩

theorem closed : Nary.Closed (List.prod : List ℂ → ℂ) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.prod : List ℂ → ℂ) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.prod : List ℂ → ℂ) := Lists.associative folds

theorem commutative : Nary.Commutative (List.prod : List ℂ → ℂ) := Lists.commutative folds

theorem unital : Nary.Unital (List.prod : List ℂ → ℂ) := Lists.unital folds

theorem absorbant : Nary.Absorbant (List.prod : List ℂ → ℂ) := Lists.absorbant folds zero_mul

theorem cancellative : ¬ Nary.Cancellative (List.prod : List ℂ → ℂ) :=
  Lists.not_cancellative folds (a := (0 : ℂ)) (b := 0) (c := 1) (by norm_num) (by norm_num)

theorem inversible : ¬ Nary.Inversible (List.prod : List ℂ → ℂ) :=
  Lists.not_inversible folds (a := (0 : ℂ)) (fun b => by rw [zero_mul]; exact zero_ne_one)

theorem idempotent : ¬ Nary.Idempotent (List.prod : List ℂ → ℂ) :=
  Lists.not_idempotent folds (a := (2 : ℂ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (List.prod : List ℂ → ℂ) :=
  Lists.not_anticommutative folds (a := (0 : ℂ)) (b := 0) (by norm_num)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.prod : List ℂ → ℂ) :=
  Lists.not_nearUnanimity folds (a := (1 : ℂ)) (b := 0) (by norm_num)

theorem malcev : ¬ Nary.Malcev (List.prod : List ℂ → ℂ) :=
  Lists.not_malcev folds (a := (0 : ℂ)) (b := 1) (by norm_num)

theorem conical : ¬ Nary.Conical (List.prod : List ℂ → ℂ) :=
  Lists.not_conical folds (a := (-1 : ℂ)) (b := -1) (by norm_num) (by norm_num)

end nary.complex.prod
