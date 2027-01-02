import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℂ, ∑) -/

namespace nary.complex.sum
open Odbas

private theorem folds : Lists.Folds (List.sum : List (ℂ) → ℂ) (· + ·) 0 :=
  ⟨List.sum_nil, fun _ _ => List.sum_cons, add_assoc, add_comm, add_zero⟩

theorem closed : Nary.Closed (List.sum : List ℂ → ℂ) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.sum : List ℂ → ℂ) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.sum : List ℂ → ℂ) := Lists.associative folds

theorem commutative : Nary.Commutative (List.sum : List ℂ → ℂ) := Lists.commutative folds

theorem unital : Nary.Unital (List.sum : List ℂ → ℂ) := Lists.unital folds

theorem cancellative : Nary.Cancellative (List.sum : List ℂ → ℂ) :=
  Lists.cancellative folds (fun _ _ _ => add_left_cancel)

theorem inversible : Nary.Inversible (List.sum : List ℂ → ℂ) :=
  Lists.inversible folds (fun a => ⟨-a, add_neg_cancel a⟩)

theorem absorbant : ¬ Nary.Absorbant (List.sum : List ℂ → ℂ) :=
  Lists.not_absorbant folds (fun z => ⟨1, by exact fun h => one_ne_zero (left_eq_add.mp h.symm)⟩)

theorem idempotent : ¬ Nary.Idempotent (List.sum : List ℂ → ℂ) :=
  Lists.not_idempotent folds (a := (1 : ℂ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (List.sum : List ℂ → ℂ) :=
  Lists.not_anticommutative folds (a := (1 : ℂ)) (b := 1) (by norm_num)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.sum : List ℂ → ℂ) :=
  Lists.not_nearUnanimity folds (a := (1 : ℂ)) (b := 0) (by norm_num)

theorem malcev : ¬ Nary.Malcev (List.sum : List ℂ → ℂ) :=
  Lists.not_malcev folds (a := (1 : ℂ)) (b := 0) (by norm_num)

end nary.complex.sum
