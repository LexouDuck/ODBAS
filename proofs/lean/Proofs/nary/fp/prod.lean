import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Odbas.Finite
import Odbas.Lists

/-! (𝔽ₚ, ∏) -/

namespace nary.fp.prod
open Odbas

private theorem folds {p : ℕ} [Fact p.Prime] : Lists.Folds (List.prod : List (ZMod p) → ZMod p) (· * ·) 1 :=
  ⟨List.prod_nil, fun _ _ => List.prod_cons, mul_assoc, mul_comm, mul_one⟩

theorem closed : ∀ (p : ℕ) [Fact p.Prime], Nary.Closed (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (p : ℕ) [Fact p.Prime], Nary.WellDefined (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.wellDefined folds

theorem associative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Associative (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.associative folds

theorem commutative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Commutative (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.commutative folds

theorem unital : ∀ (p : ℕ) [Fact p.Prime], Nary.Unital (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.unital folds

theorem absorbant :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Absorbant (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.absorbant folds zero_mul

theorem cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Cancellative (List.prod : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_cancellative folds (a := (0 : ZMod 3)) (b := 0) (c := 1) (by decide) (by decide) (h 3)

theorem inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Inversible (List.prod : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_inversible folds (a := (0 : ZMod 3)) (fun b => by revert b; decide) (h 3)

theorem idempotent :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Idempotent (List.prod : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_idempotent folds (a := (2 : ZMod 3)) (by decide) (h 3)

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Anticommutative (List.prod : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_anticommutative folds (a := (0 : ZMod 3)) (b := 0) (by decide) (h 3)

theorem near_unanimity :
    ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.NearUnanimity (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.not_nearUnanimity folds (a := 1) (b := 0) (by rw [mul_zero, mul_zero]; exact zero_ne_one)

theorem malcev : ∀ (p : ℕ) [Fact p.Prime], ¬ Nary.Malcev (List.prod : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.not_malcev folds (a := 0) (b := 1) (by rw [zero_mul]; exact zero_ne_one)

theorem conical : ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Conical (List.prod : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_conical folds (a := (2 : ZMod 3)) (b := 2) (by decide) (by decide) (h 3)

end nary.fp.prod
