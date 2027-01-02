import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℝ, ∑) -/

namespace nary.real.sum
open Odbas

private theorem folds : Lists.Folds (List.sum : List (ℝ) → ℝ) (· + ·) 0 :=
  ⟨List.sum_nil, fun _ _ => List.sum_cons, add_assoc, add_comm, add_zero⟩

theorem closed : Nary.Closed (List.sum : List ℝ → ℝ) := Lists.closed folds

theorem well_defined : Nary.WellDefined (List.sum : List ℝ → ℝ) := Lists.wellDefined folds

theorem associative : Nary.Associative (List.sum : List ℝ → ℝ) := Lists.associative folds

theorem commutative : Nary.Commutative (List.sum : List ℝ → ℝ) := Lists.commutative folds

theorem unital : Nary.Unital (List.sum : List ℝ → ℝ) := Lists.unital folds

theorem cancellative : Nary.Cancellative (List.sum : List ℝ → ℝ) :=
  Lists.cancellative folds (fun _ _ _ => add_left_cancel)

theorem inversible : Nary.Inversible (List.sum : List ℝ → ℝ) :=
  Lists.inversible folds (fun a => ⟨-a, add_neg_cancel a⟩)

theorem absorbant : ¬ Nary.Absorbant (List.sum : List ℝ → ℝ) :=
  Lists.not_absorbant folds (fun z => ⟨1, by exact fun h => one_ne_zero (left_eq_add.mp h.symm)⟩)

theorem idempotent : ¬ Nary.Idempotent (List.sum : List ℝ → ℝ) :=
  Lists.not_idempotent folds (a := (1 : ℝ)) (by norm_num)

theorem anticommutative : ¬ Nary.Anticommutative (List.sum : List ℝ → ℝ) :=
  Lists.not_anticommutative folds (a := (1 : ℝ)) (b := 1) (by norm_num)

theorem near_unanimity : ¬ Nary.NearUnanimity (List.sum : List ℝ → ℝ) :=
  Lists.not_nearUnanimity folds (a := (1 : ℝ)) (b := 0) (by norm_num)

theorem malcev : ¬ Nary.Malcev (List.sum : List ℝ → ℝ) :=
  Lists.not_malcev folds (a := (1 : ℝ)) (b := 0) (by norm_num)

end nary.real.sum
