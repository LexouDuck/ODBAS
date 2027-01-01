import Odbas.ListSums

/-! ([-1;1], ∑) -/

namespace nary.interval_11.sum
open Odbas

private theorem zero : -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := ⟨by norm_num, zero_le_one⟩
private def one : {x : ℝ // -1 ≤ x ∧ x ≤ 1} := ⟨1, by norm_num, le_rfl⟩
private theorem big : ¬ (-1 ≤ one.1 + one.1 ∧ one.1 + one.1 ≤ 1) := by norm_num [one]

theorem closed :
    ¬ PartialNary.Closed (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_closed (a := one) big

theorem well_defined :
    PartialNary.WellDefined (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.wellDefined

theorem associative :
    ¬ PartialNary.Associative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
  -- 1 + 1 is not defined, but 1 + 1 − 1 is
  obtain ⟨x, k, _⟩ := (h [] [one, one] [⟨-1, le_rfl, by norm_num⟩] one (by simp)).mpr (by simp [one])
  have k : one.1 + one.1 = x.1 := by simpa using k
  exact big (k ▸ x.2)

theorem flexible :
    PartialNary.Flexible (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.flexible

theorem commutative :
    PartialNary.Commutative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.commutative

theorem unital :
    PartialNary.Unital (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.unital zero

theorem idempotent :
    ¬ PartialNary.Idempotent (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_idempotent (a := one) one_ne_zero

theorem cancellative :
    PartialNary.Cancellative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.cancellative

theorem inversible :
    PartialNary.Inversible (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  ⟨⟨0, zero⟩, PartSum.neutral zero, fun a =>
  ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, by simp, by simp⟩⟩

theorem anticommutative :
    ¬ PartialNary.Anticommutative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_anticommutative (a := one) big

theorem absorbant :
    ¬ PartialNary.Absorbant (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_absorbant (a := one) one_ne_zero

end nary.interval_11.sum
