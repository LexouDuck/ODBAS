import Odbas.ListSums
import Odbas.NearMisses

/-! ([0;1], ∑) -/

namespace nary.interval_01.sum
open Odbas

private theorem zero : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := ⟨le_rfl, zero_le_one⟩
private def one : {x : ℝ // 0 ≤ x ∧ x ≤ 1} := ⟨1, zero_le_one, le_rfl⟩
private theorem big : ¬ (0 ≤ one.1 + one.1 ∧ one.1 + one.1 ≤ 1) := by norm_num [one]

theorem closed :
    ¬ PartialNary.Closed (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_closed (a := one) big

theorem well_defined :
    PartialNary.WellDefined (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.wellDefined

theorem associative :
    PartialNary.Associative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.associative zero
  (fun _ _ _ _ _ _ h => ⟨by linarith, by linarith [h.2]⟩) fun _ h => h.1

theorem flexible :
    PartialNary.Flexible (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.flexible

theorem commutative :
    PartialNary.Commutative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.commutative

theorem unital :
    PartialNary.Unital (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.unital zero

theorem idempotent :
    ¬ PartialNary.Idempotent (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_idempotent (a := one) one_ne_zero

theorem cancellative :
    PartialNary.Cancellative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.cancellative

theorem inversible :
    ¬ PartialNary.Inversible (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun ⟨e, n, h⟩ => by
  obtain ⟨b, k, _⟩ := h one
  have k : 1 + b.1 = e.1 := by simpa [one] using k
  rw [PartSum.only zero n] at k
  have : (0 : ℝ) ≤ b.1 := b.2.1
  have : (1 : ℝ) + b.1 = 0 := k
  linarith

theorem anticommutative :
    ¬ PartialNary.Anticommutative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_anticommutative (a := one) big

theorem absorbant :
    ¬ PartialNary.Absorbant (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  PartSum.not_absorbant (a := one) one_ne_zero

theorem absorbant_where_defined :
    PartialNary.WhereDefined.Absorbant (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  ⟨one, ⟨[one], one, by simp, by simp [one]⟩, fun l v h k => by
  -- the others are not below 0, so they have to be 0
  have a : one.1 ≤ (l.map (·.1)).sum := List.single_le_sum
    (by simpa using fun a h _ _ => h) _ (List.mem_map_of_mem h)
  exact Subtype.ext (le_antisymm v.2.2 (a.trans_eq k))⟩

end nary.interval_01.sum
