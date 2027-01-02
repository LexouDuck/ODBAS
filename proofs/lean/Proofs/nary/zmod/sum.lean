import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! (ℤ/nℤ, ∑) -/

namespace nary.zmod.sum
open Odbas

private theorem folds {n : ℕ} [NeZero n] : Lists.Folds (List.sum : List (ZMod n) → ZMod n) (· + ·) 0 :=
  ⟨List.sum_nil, fun _ _ => List.sum_cons, add_assoc, add_comm, add_zero⟩

theorem closed : ∀ (n : ℕ) [NeZero n], Nary.Closed (List.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (List.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.wellDefined folds

theorem associative : ∀ (n : ℕ) [NeZero n], Nary.Associative (List.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.associative folds

theorem commutative : ∀ (n : ℕ) [NeZero n], Nary.Commutative (List.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.commutative folds

theorem unital : ∀ (n : ℕ) [NeZero n], Nary.Unital (List.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.unital folds

theorem cancellative :
    ∀ (n : ℕ) [NeZero n], Nary.Cancellative (List.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.cancellative folds (fun _ _ _ => add_left_cancel)

theorem inversible : ∀ (n : ℕ) [NeZero n], Nary.Inversible (List.sum : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.inversible folds (fun a => ⟨-a, add_neg_cancel a⟩)

theorem absorbant : ¬ ∀ (n : ℕ) [NeZero n], Nary.Absorbant (List.sum : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_absorbant folds (fun z => ⟨1, by revert z; decide⟩) (h 3)

theorem idempotent : ¬ ∀ (n : ℕ) [NeZero n], Nary.Idempotent (List.sum : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_idempotent folds (a := (1 : ZMod 3)) (by decide) (h 3)

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Anticommutative (List.sum : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_anticommutative folds (a := (1 : ZMod 3)) (b := 1) (by decide) (h 3)

theorem near_unanimity :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.NearUnanimity (List.sum : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_nearUnanimity folds (a := (1 : ZMod 3)) (b := 0) (by decide) (h 3)

theorem malcev : ¬ ∀ (n : ℕ) [NeZero n], Nary.Malcev (List.sum : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_malcev folds (a := (1 : ZMod 3)) (b := 0) (by decide) (h 3)

end nary.zmod.sum
