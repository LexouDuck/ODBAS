import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, ⋁) -/

namespace nary.bits.or
open Odbas

private theorem folds {n : ℕ} : Lists.Folds (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) (Bits.each Bool.or) (Bits.all false) :=
  Lists.folds Bits.or.associative Bits.or.commutative fun a => (Bits.or.neutral a).1

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.wellDefined folds

theorem closed :
    ∀ (n : ℕ) [NeZero n], Nary.Closed (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.closed folds

theorem unital :
    ∀ (n : ℕ) [NeZero n], Nary.Unital (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.unital folds

theorem inversible :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Inversible (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_inversible folds (a := Bits.all true) (fun b h => absurd (congrFun h 0) (by show Bool.or true (b 0) ≠ false; generalize b 0 = y; revert y; decide))

theorem associative :
    ∀ (n : ℕ) [NeZero n], Nary.Associative (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.associative folds

theorem flexible :
    ∀ (n : ℕ) [NeZero n], Nary.Flexible (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.flexible folds

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Nary.Commutative (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.commutative folds

theorem absorbant :
    ∀ (n : ℕ) [NeZero n], Nary.Absorbant (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.absorbant folds Bits.or.takes

theorem idempotent :
    ∀ (n : ℕ) [NeZero n], Nary.Idempotent (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.idempotent folds Bits.or.idempotent

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Conservative (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun h => Lists.not_conservative folds (a := (fun i => i = 0)) (b := (fun i => i = 1)) (by decide) (by decide) (h 2)

theorem conical :
    ∀ (n : ℕ) [NeZero n], Nary.Conical (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.conical folds fun a b h => by constructor <;> funext i <;> have := congrFun h i <;> simp_all [Bits.each, Bits.all]

theorem cancellative :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Cancellative (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_cancellative folds (a := Bits.all true) (b := Bits.all true) (c := Bits.all false) rfl (fun h => absurd (congrFun h 0) Bool.noConfusion)

theorem anticommutative :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Anticommutative (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_anticommutative folds (a := Bits.all true) (b := Bits.all true) fun h => absurd (congrFun h 0) Bool.noConfusion

theorem near_unanimity :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.NearUnanimity (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_nearUnanimity folds (a := Bits.all false) (b := Bits.all true) fun h => absurd (congrFun h 0) Bool.noConfusion

theorem malcev :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Malcev (List.foldr (Odbas.Bits.each Bool.or) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_malcev folds (a := Bits.all true) (b := Bits.all false) fun h => absurd (congrFun h 0) Bool.noConfusion

end nary.bits.or
