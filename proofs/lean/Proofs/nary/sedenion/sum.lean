import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Odbas.Lists
import Odbas.Octonions

/-! (𝕊, ∑) -/

namespace nary.sedenion.sum
open Odbas

private theorem folds : Lists.Folds (List.sum : List (Odbas.Sedenion) → Odbas.Sedenion) (· + ·) 0 :=
  ⟨List.sum_nil, fun _ _ => List.sum_cons, add_assoc, add_comm, add_zero⟩
private theorem four : (1 : Odbas.Sedenion) + 1 + (1 + 1) ≠ 0 := fun h =>
  Hypercomplex.nsmul_ne 3 (by rw [← h, succ_nsmul, succ_nsmul, succ_nsmul, one_nsmul, add_assoc])

theorem closed : Nary.Closed (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.closed folds

theorem well_defined : Nary.WellDefined (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.wellDefined folds

theorem associative : Nary.Associative (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.associative folds

theorem commutative : Nary.Commutative (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.commutative folds

theorem unital : Nary.Unital (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.unital folds

theorem cancellative : Nary.Cancellative (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.cancellative folds (fun _ _ _ => add_left_cancel)

theorem inversible : Nary.Inversible (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.inversible folds (fun a => ⟨-a, add_neg_cancel a⟩)

theorem absorbant : ¬ Nary.Absorbant (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.not_absorbant folds (fun z => ⟨1, by exact fun h => one_ne_zero (left_eq_add.mp h.symm)⟩)

theorem idempotent : ¬ Nary.Idempotent (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.not_idempotent folds (a := (1 : Odbas.Sedenion)) (fun h => one_ne_zero (left_eq_add.mp h.symm))

theorem anticommutative :
    ¬ Nary.Anticommutative (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.not_anticommutative folds (a := (1 : Odbas.Sedenion)) (b := 1) four

theorem near_unanimity : ¬ Nary.NearUnanimity (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.not_nearUnanimity folds (a := (1 : Sedenion)) (b := 0) (by rw [add_zero]; exact fun h => one_ne_zero (add_eq_left.mp h))

theorem malcev : ¬ Nary.Malcev (List.sum : List Odbas.Sedenion → Odbas.Sedenion) :=
  Lists.not_malcev folds (a := (1 : Sedenion)) (b := 0) (fun h => Hypercomplex.nsmul_ne 1 (by rw [← h, succ_nsmul, one_nsmul, add_zero]))

end nary.sedenion.sum
