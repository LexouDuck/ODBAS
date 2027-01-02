import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℤₚ, ∑) -/

namespace nary.padic_int.sum
open Odbas

private theorem folds {p : ℕ} [Fact p.Prime] : Lists.Folds (List.sum : List (PadicInt p) → PadicInt p) (· + ·) 0 :=
  ⟨List.sum_nil, fun _ _ => List.sum_cons, add_assoc, add_comm, add_zero⟩

theorem closed :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Closed (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (p : ℕ) [Fact p.Prime], Nary.WellDefined (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.wellDefined folds

theorem associative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Associative (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.associative folds

theorem commutative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Commutative (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.commutative folds

theorem unital :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Unital (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.unital folds

theorem cancellative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Cancellative (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.cancellative folds (fun _ _ _ => add_left_cancel)

theorem inversible :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Inversible (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.inversible folds (fun a => ⟨-a, add_neg_cancel a⟩)

theorem absorbant :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Absorbant (List.sum : List (PadicInt p) → PadicInt p) :=
  fun h => Lists.not_absorbant folds (fun z => ⟨1, by exact fun h => one_ne_zero (left_eq_add.mp h.symm)⟩) (h 2)

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Idempotent (List.sum : List (PadicInt p) → PadicInt p) :=
  fun h => Lists.not_idempotent folds (a := (1 : PadicInt 2)) (by norm_num) (h 2)

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Anticommutative (List.sum : List (PadicInt p) → PadicInt p) :=
  fun h => Lists.not_anticommutative folds (a := (1 : PadicInt 2)) (b := 1) (by norm_num) (h 2)

theorem near_unanimity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.NearUnanimity (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.not_nearUnanimity folds (a := 1) (b := 0) (by rw [add_zero]; exact fun h => one_ne_zero (add_eq_left.mp h))

theorem malcev : ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.Malcev (List.sum : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.not_malcev folds (a := 1) (b := 0) (by rw [add_zero, one_add_one_eq_two]; exact two_ne_zero)

end nary.padic_int.sum
