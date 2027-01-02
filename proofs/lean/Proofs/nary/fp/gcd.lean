import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Lists
import Proofs.binary.fp.gcd

/-! (𝔽ₚ, gcd) -/

namespace nary.fp.gcd
open Odbas

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private theorem folds {p : ℕ} [Fact p.Prime] : Lists.Folds (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) (Residues.lift Nat.gcd : ZMod p → ZMod p → ZMod p) 0 :=
  Lists.folds (binary.fp.gcd.associative p) (binary.fp.gcd.commutative p) (fun a => by rw [Residues.lift, ZMod.val_zero, Nat.gcd_zero_right, ZMod.natCast_zmod_val])

theorem closed :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Closed (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.closed folds

theorem well_defined :
    ∀ (p : ℕ) [Fact p.Prime], Nary.WellDefined (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.wellDefined folds

theorem associative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Associative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.associative folds

theorem commutative :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Commutative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.commutative folds

theorem unital :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Unital (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.unital folds

theorem idempotent :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Idempotent (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.idempotent folds (binary.fp.gcd.idempotent _)

theorem inversible :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Inversible (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_inversible folds (a := (1 : ZMod 7)) (fun b => by revert b; decide) (h 7)

theorem cancellative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Cancellative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_cancellative folds (a := (1 : ZMod 7)) (b := 1) (c := 0) (by decide) (by decide) (h 7)

theorem absorbant :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Absorbant (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun p _ => by
  obtain ⟨z, h⟩ := binary.fp.gcd.absorbant p
  exact Lists.absorbant folds fun a => (h a).2

theorem anticommutative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Anticommutative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_anticommutative folds (a := (1 : ZMod 7)) (b := 1) (by decide) (h 7)

theorem conservative :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Conservative (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_conservative folds (a := (2 : ZMod 7)) (b := 3) (by decide) (by decide) (h 7)

theorem conical :
    ∀ (p : ℕ) [Fact p.Prime], Nary.Conical (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun _ _ => Lists.conical folds Residues.gcd_zero

theorem malcev :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.Malcev (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_malcev folds (a := (1 : ZMod 7)) (b := 0) (by decide) (h 7)

theorem near_unanimity :
    ¬ ∀ (p : ℕ) [Fact p.Prime], Nary.NearUnanimity (List.foldr (Odbas.Residues.lift Nat.gcd) 0 : List (ZMod p) → ZMod p) :=
  fun h => Lists.not_nearUnanimity folds (a := (0 : ZMod 7)) (b := 1) (by decide) (h 7)

end nary.fp.gcd
