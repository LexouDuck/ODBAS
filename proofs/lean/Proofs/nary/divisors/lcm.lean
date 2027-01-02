import Odbas
import Odbas.Lists
import Proofs.binary.divisors.lcm

/-! (Div(n), lcm) -/

namespace nary.divisors.lcm
open Odbas

private theorem ne : (⊥ : Divisors 6) ≠ ⊤ := Divisors.bot_ne_top (by decide)
private theorem folds {n : ℕ} [NeZero n] : Lists.Folds (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) (Divisors.lcm : Divisors n → Divisors n → Divisors n) ⊥ :=
  Lists.folds (binary.divisors.lcm.associative n) (binary.divisors.lcm.commutative n) (sup_bot_eq : ∀ a : Divisors n, _)

theorem closed :
    ∀ (n : ℕ) [NeZero n], Nary.Closed (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.wellDefined folds

theorem associative :
    ∀ (n : ℕ) [NeZero n], Nary.Associative (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.associative folds

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Nary.Commutative (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.commutative folds

theorem unital :
    ∀ (n : ℕ) [NeZero n], Nary.Unital (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.unital folds

theorem idempotent :
    ∀ (n : ℕ) [NeZero n], Nary.Idempotent (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.idempotent folds (binary.divisors.lcm.idempotent _)

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Inversible (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun h => Lists.not_inversible folds (a := (⊤ : Divisors 6)) (fun b h => ne.symm ((top_sup_eq b).symm.trans h)) (h 6)

theorem cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Cancellative (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun h => Lists.not_cancellative folds (a := (⊤ : Divisors 6)) (b := ⊤) (c := ⊥) ((top_sup_eq _).trans (top_sup_eq _).symm) ne.symm (h 6)

theorem absorbant :
    ∀ (n : ℕ) [NeZero n], Nary.Absorbant (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.absorbant folds top_sup_eq

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Anticommutative (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun h => Lists.not_anticommutative folds (a := (⊤ : Divisors 6)) (b := ⊤) (fun h => ne.symm (.trans (by rw [binary.divisors.lcm.idempotent 6 _, binary.divisors.lcm.idempotent 6 _]) h)) (h 6)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Conservative (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun h => Lists.not_conservative folds (a := (⟨2, by decide⟩ : Divisors 6)) (b := ⟨3, by decide⟩)
    (fun h => absurd (congrArg Subtype.val h) (by decide))
    (fun h => absurd (congrArg Subtype.val h) (by decide)) (h 6)

theorem conical :
    ∀ (n : ℕ) [NeZero n], Nary.Conical (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun _ _ => Lists.conical folds fun _ _ => sup_eq_bot_iff.mp

theorem malcev :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Malcev (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun h => Lists.not_malcev folds (a := (⊤ : Divisors 6)) (b := ⊥) (fun h => ne.symm ((top_sup_eq _).symm.trans h)) (h 6)

theorem near_unanimity :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.NearUnanimity (List.foldr Odbas.Divisors.lcm ⊥ : List (Odbas.Divisors n) → Odbas.Divisors n) :=
  fun h => Lists.not_nearUnanimity folds (a := (⊥ : Divisors 6)) (b := ⊤)
    (fun h => ne.symm (((bot_sup_eq _).trans (bot_sup_eq _)).symm.trans h)) (h 6)

end nary.divisors.lcm
