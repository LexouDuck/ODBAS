import Odbas
import Odbas.BitFacts
import Odbas.Bits

/-! (𝔹ⁿ, ⊻) -/

namespace nary.bits.xor
open Odbas

private theorem folds {n : ℕ} : Lists.Folds (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) (Bits.each Bool.xor) (Bits.all false) :=
  Lists.folds Bits.xor.associative Bits.xor.commutative fun a => (Bits.xor.neutral a).1

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.wellDefined folds

theorem closed :
    ∀ (n : ℕ) [NeZero n], Nary.Closed (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.closed folds

theorem unital :
    ∀ (n : ℕ) [NeZero n], Nary.Unital (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.unital folds

theorem inversible :
    ∀ (n : ℕ) [NeZero n], Nary.Inversible (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.inversible folds fun a => ⟨a, Bits.xor.self a⟩

theorem cancellative :
    ∀ (n : ℕ) [NeZero n], Nary.Cancellative (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.cancellative folds fun a b c h => (Halves.back Bits.xor a b).symm.trans ((congrArg _ h).trans (Halves.back Bits.xor a c))

theorem associative :
    ∀ (n : ℕ) [NeZero n], Nary.Associative (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.associative folds

theorem flexible :
    ∀ (n : ℕ) [NeZero n], Nary.Flexible (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.flexible folds

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Nary.Commutative (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.commutative folds

theorem anticommutative :
    ∀ (n : ℕ) [NeZero n], Nary.Anticommutative (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.anticommutative folds fun a b => by rw [Bits.xor.commutative b a]; exact Bits.xor.self _

theorem absorbant :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Absorbant (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_absorbant folds fun z => ⟨Bits.all true, fun h => absurd (congrFun h 0) (by show Bool.xor (z 0) true ≠ z 0; generalize z 0 = y; revert y; decide)⟩

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Conservative (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun h => Lists.not_conservative folds (a := (fun i => i = 0)) (b := (fun i => i = 1)) (by decide) (by decide) (h 2)

theorem malcev :
    ∀ (n : ℕ) [NeZero n], Nary.Malcev (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.malcev folds (Halves.back Bits.xor)

theorem near_unanimity :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.NearUnanimity (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_nearUnanimity folds (a := Bits.all true) (b := Bits.all false) fun h => absurd (congrFun h 0) Bool.noConfusion

theorem replication_invariant :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.ReplicationInvariant (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_replicationInvariant folds (a := Bits.all true) fun h => absurd (congrFun h 0) Bool.noConfusion

theorem idempotent :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Idempotent (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_idempotent folds (a := Bits.all true) fun h => absurd (congrFun h 0) Bool.noConfusion

theorem conical :
    ∀ (n : ℕ) [NeZero n], ¬ Nary.Conical (List.foldr (Odbas.Bits.each Bool.xor) (fun _ => false) : List (Odbas.Bits n) → Odbas.Bits n) :=
  fun n _ => Lists.not_conical folds (a := Bits.all true) (b := Bits.all true) rfl fun h => absurd (congrFun h 0) Bool.noConfusion

end nary.bits.xor
