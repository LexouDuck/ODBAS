import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℤₚ, ∏) -/

namespace nary.padic_int.prod
open Odbas

private theorem folds {p : ℕ} [Fact p.Prime] : Lists.Folds (List.prod : List (PadicInt p) → PadicInt p) (· * ·) 1 :=
  ⟨List.prod_nil, fun _ _ => List.prod_cons, mul_assoc, mul_comm, mul_one⟩

theorem closed :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Closed (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (p : ℕ) [Fact p.Prime], Nary.WellDefined (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.wellDefined folds

theorem associative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Associative (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.associative folds

theorem commutative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Commutative (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.commutative folds

theorem unital :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Unital (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.unital folds

theorem absorbant :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Absorbant (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.absorbant folds zero_mul

theorem cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Cancellative (List.prod : List (PadicInt p) → PadicInt p) :=
  fun h => Lists.not_cancellative folds (a := (0 : PadicInt 2)) (b := 0) (c := 1) (by norm_num) (by norm_num) (h 2)

theorem inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Inversible (List.prod : List (PadicInt p) → PadicInt p) :=
  fun h => Lists.not_inversible folds (a := (0 : PadicInt 2)) (fun b => by rw [zero_mul]; exact zero_ne_one) (h 2)

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Idempotent (List.prod : List (PadicInt p) → PadicInt p) :=
  fun h => Lists.not_idempotent folds (a := (2 : PadicInt 2)) (fun h => by have h : (2 : PadicInt 2) * 2 = 2 := h; have := mul_right_cancel₀ two_ne_zero (h.trans (one_mul 2).symm); norm_num at this) (h 2)

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Anticommutative (List.prod : List (PadicInt p) → PadicInt p) :=
  fun h => Lists.not_anticommutative folds (a := (0 : PadicInt 2)) (b := 0) (by norm_num) (h 2)

theorem near_unanimity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.NearUnanimity (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.not_nearUnanimity folds (a := 1) (b := 0) (by rw [mul_zero, mul_zero]; exact zero_ne_one)

theorem malcev :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.Malcev (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.not_malcev folds (a := 0) (b := 1) (by rw [zero_mul]; exact zero_ne_one)

theorem conical :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.Conical (List.prod : List (PadicInt p) → PadicInt p) :=
  fun _ _ => Lists.not_conical folds (a := -1) (b := -1) (by rw [neg_mul_neg, one_mul])
    (fun h => two_ne_zero (α := PadicInt _) (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h.symm))

end nary.padic_int.prod
