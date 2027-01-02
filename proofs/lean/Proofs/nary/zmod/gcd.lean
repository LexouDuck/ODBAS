import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Lists
import Proofs.binary.zmod.gcd

/-! (ℤ/nℤ, gcd) -/

namespace nary.zmod.gcd
open Odbas

private theorem folds {n : ℕ} [NeZero n] : Lists.Folds (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) (Residues.lift Nat.gcd : ZMod n → ZMod n → ZMod n) 0 :=
  Lists.folds (binary.zmod.gcd.associative n) (binary.zmod.gcd.commutative n) (fun a => by rw [Residues.lift, ZMod.val_zero, Nat.gcd_zero_right, ZMod.natCast_zmod_val])

theorem closed :
    ∀ (n : ℕ) [NeZero n], Nary.Closed (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (n : ℕ) [NeZero n], Nary.WellDefined (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.wellDefined folds

theorem associative :
    ∀ (n : ℕ) [NeZero n], Nary.Associative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.associative folds

theorem commutative :
    ∀ (n : ℕ) [NeZero n], Nary.Commutative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.commutative folds

theorem unital :
    ∀ (n : ℕ) [NeZero n], Nary.Unital (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.unital folds

theorem idempotent :
    ∀ (n : ℕ) [NeZero n], Nary.Idempotent (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.idempotent folds (binary.zmod.gcd.idempotent _)

theorem inversible :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Inversible (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_inversible folds (a := (1 : ZMod 6)) (fun b => by revert b; decide) (h 6)

theorem cancellative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Cancellative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_cancellative folds (a := (1 : ZMod 6)) (b := 1) (c := 0) (by decide) (by decide) (h 6)

theorem absorbant :
    ∀ (n : ℕ) [NeZero n], Nary.Absorbant (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun n _ => by
  obtain ⟨z, h⟩ := binary.zmod.gcd.absorbant n
  exact Lists.absorbant folds fun a => (h a).2

theorem anticommutative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Anticommutative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_anticommutative folds (a := (1 : ZMod 6)) (b := 1) (by decide) (h 6)

theorem conservative :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Conservative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_conservative folds (a := (2 : ZMod 6)) (b := 3) (by decide) (by decide) (h 6)

theorem conical :
    ∀ (n : ℕ) [NeZero n], Nary.Conical (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun _ _ => Lists.conical folds Residues.gcd_zero

theorem malcev :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.Malcev (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_malcev folds (a := (1 : ZMod 6)) (b := 0) (by decide) (h 6)

theorem near_unanimity :
    ¬ ∀ (n : ℕ) [NeZero n], Nary.NearUnanimity (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod n) → ZMod n) :=
  fun h => Lists.not_nearUnanimity folds (a := (0 : ZMod 6)) (b := 1) (by decide) (h 6)

end nary.zmod.gcd
