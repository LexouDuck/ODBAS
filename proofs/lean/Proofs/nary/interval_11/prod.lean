import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Lists

/-! ([-1;1], ∏) -/

namespace nary.interval_11.prod
open Odbas

private abbrev I := {x : ℝ // -1 ≤ x ∧ x ≤ 1}
private theorem folds : Lists.Folds (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List I → I)
    (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ where
  nil := rfl
  cons _ _ := rfl
  assoc a b c := Subtype.ext (mul_assoc _ _ _)
  comm a b := Subtype.ext (mul_comm _ _)
  neutral a := Subtype.ext (mul_one _)

theorem closed :
    Nary.Closed (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.closed folds

theorem well_defined :
    Nary.WellDefined (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.wellDefined folds

theorem associative :
    Nary.Associative (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.associative folds

theorem commutative :
    Nary.Commutative (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.commutative folds

theorem unital :
    Nary.Unital (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.unital folds

theorem absorbant :
    Nary.Absorbant (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.absorbant folds (z := ⟨0, by norm_num⟩) (fun a => Subtype.ext (zero_mul _))

theorem cancellative :
    ¬ Nary.Cancellative (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.not_cancellative folds (a := ⟨0, by norm_num⟩) (b := ⟨0, by norm_num⟩) (c := ⟨1 / 2, by norm_num⟩) (Subtype.ext ((zero_mul _).trans (zero_mul _).symm)) (fun h => by have := congrArg Subtype.val h; norm_num at this)

theorem inversible :
    ¬ Nary.Inversible (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.not_inversible folds (a := ⟨0, by norm_num⟩) (fun b h => by have := congrArg Subtype.val h; norm_num at this)

theorem idempotent :
    ¬ Nary.Idempotent (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.not_idempotent folds (a := ⟨1 / 2, by norm_num⟩) (fun h => by have := congrArg Subtype.val h; norm_num at this)

theorem anticommutative :
    ¬ Nary.Anticommutative (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.not_anticommutative folds (a := ⟨0, by norm_num⟩) (b := ⟨0, by norm_num⟩) (fun h => by have := congrArg Subtype.val h; norm_num at this)

theorem near_unanimity :
    ¬ Nary.NearUnanimity (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.not_nearUnanimity folds (a := ⟨1, by norm_num⟩) (b := ⟨0, by norm_num⟩) (fun h => by have := congrArg Subtype.val h; norm_num at this)

theorem malcev :
    ¬ Nary.Malcev (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.not_malcev folds (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩) (fun h => by have := congrArg Subtype.val h; norm_num at this)

theorem conical :
    ¬ Nary.Conical (fun l => l.foldr (fun a b => ⟨a.1 * b.1, abs_le.mp ((abs_mul a.1 b.1).trans_le (mul_le_one₀ (abs_le.mpr a.2) (abs_nonneg _) (abs_le.mpr b.2)))⟩) ⟨1, by norm_num⟩ : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1}) :=
  Lists.not_conical folds (a := ⟨-1, by norm_num⟩) (b := ⟨-1, by norm_num⟩) (Subtype.ext (by norm_num)) (fun h => by have := congrArg Subtype.val h; norm_num at this)

end nary.interval_11.prod
