import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℤ/nℤ, ∏) -/

namespace nary.zmod.prod
open Odbas

private theorem folds {n : ℕ} [NeZero n] : Lists.Folds (List.prod : List (ZMod n) → ZMod n) (· * ·) 1 :=
  ⟨List.prod_nil, fun _ _ => List.prod_cons, mul_assoc, mul_comm, mul_one⟩

theorem closed : ∀ (n : ℕ) [NeZero n], Nary.Closed (List.prod : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (List.prod : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.wellDefined folds

theorem associative :
    ∀ (n : ℕ) [NeZero n], Nary.Associative (List.prod : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.associative folds

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Nary.Commutative (List.prod : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.commutative folds

theorem unital : ∀ (n : ℕ) [NeZero n], Nary.Unital (List.prod : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.unital folds

theorem absorbant : ∀ (n : ℕ) [NeZero n], Nary.Absorbant (List.prod : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.absorbant folds zero_mul

theorem cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Cancellative (List.prod : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_cancellative folds (a := (0 : ZMod 3)) (b := 0) (c := 1) (by decide) (by decide) (h 3)

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Inversible (List.prod : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_inversible folds (a := (0 : ZMod 3)) (fun b => by revert b; decide) (h 3)

theorem idempotent :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Idempotent (List.prod : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_idempotent folds (a := (2 : ZMod 3)) (by decide) (h 3)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Anticommutative (List.prod : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_anticommutative folds (a := (0 : ZMod 3)) (b := 0) (by decide) (h 3)

theorem near_unanimity :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.NearUnanimity (List.prod : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_nearUnanimity folds (a := (1 : ZMod 3)) (b := 0) (by decide) (h 3)

theorem malcev : ¬ ∀ (n : ℕ) [NeZero n], Nary.Malcev (List.prod : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_malcev folds (a := (0 : ZMod 3)) (b := 1) (by decide) (h 3)

theorem conical : ¬ ∀ (n : ℕ) [NeZero n], Nary.Conical (List.prod : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_conical folds (a := (2 : ZMod 3)) (b := 2) (by decide) (by decide) (h 3)

end nary.zmod.prod
