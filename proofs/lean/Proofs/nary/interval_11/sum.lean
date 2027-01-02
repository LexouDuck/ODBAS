import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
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

theorem preassociative :
    ¬ PartialNary.Preassociative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
    -- neither 1 + 1 nor 1 + 1 + 1 has a result, but 1 + 1 − 1 and 1 + 1 + 1 − 1 are not both 1
    have minus : -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 := ⟨le_rfl, by norm_num⟩
    have no (x : ℝ) (v : {x : ℝ // -1 ≤ x ∧ x ≤ 1}) (k : 1 < x) : x ≠ v.1 := fun e => by linarith [v.2.2]
    have k := (h [] [one, one] [one, one, one] [⟨-1, minus⟩] (by simp) (by simp) (fun v => iff_of_false
      (fun e => no _ v (by norm_num [one]) e) fun e => no _ v (by norm_num [one]) e) one).mp (by norm_num [one])
    norm_num [one] at k

theorem barycentrically_associative :
    ¬ PartialNary.BarycentricallyAssociative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
    -- 1/4 and 1/4 are not the same as 1/2 and 1/2
    have k := (h [] [⟨1 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩] [] ⟨1 / 2, by norm_num⟩ (by simp) (by norm_num) ⟨1, by norm_num⟩).mp (by
      simp only [List.length_cons, List.length_nil, List.replicate, List.append_nil, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num)
    norm_num at k

theorem medial :
    PartialNary.Medial (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun m n a r c hr hc v => by
    have e : (List.ofFn r |>.map (·.1)).sum = (List.ofFn c |>.map (·.1)).sum := by
      rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
      have row (i) : (r i).1 = ∑ j, (a i j).1 := by rw [← hr i, List.map_ofFn, List.sum_ofFn]; rfl
      have column (j) : (c j).1 = ∑ i, (a i j).1 := by rw [← hc j, List.map_ofFn, List.sum_ofFn]; rfl
      simp only [Function.comp_apply, row, column]
      exact Finset.sum_comm
    show _ = v.1 ↔ _ = v.1
    rw [e]

theorem totally_symmetric :
    ¬ PartialNary.TotallySymmetric (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
    have k := (h [⟨1 / 4, by norm_num⟩] [⟨1 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩] (by simp) (by simp) (by simp) ⟨1 / 4, by norm_num⟩).mp (by simp)
    norm_num at k

theorem divisible :
    ¬ PartialNary.Divisible (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
    obtain ⟨x, k, _⟩ := h [⟨1, by norm_num⟩] [] ⟨-1, by norm_num⟩
    have k : 1 + x.1 = -1 := by simpa using k
    linarith [x.2.1]

theorem cyclic :
    PartialNary.Cyclic (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun a l v => PartSum.commutative _ _ v (List.perm_append_singleton a l).symm

theorem replication_invariant :
    ¬ PartialNary.ReplicationInvariant (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
  have h := (h [one] 1 (List.cons_ne_nil _ _) one).mpr (by simp)
  norm_num [one] at h

theorem conservative :
    ¬ PartialNary.Conservative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => closed fun l n => (h l n).imp fun _ => And.left

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
  have h := h one ⟨0, zero⟩ 2 0 (Nat.le_refl 2)
  norm_num [one] at h

theorem malcev :
    ¬ PartialNary.Malcev (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
  have h := (h one ⟨0, zero⟩).1
  norm_num [one] at h

theorem conical :
    ¬ PartialNary.Conical (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // -1 ≤ x ∧ x ≤ 1} → {x : ℝ // -1 ≤ x ∧ x ≤ 1} → Prop) :=
  fun ⟨e, n, h⟩ => by
  cases PartSum.only zero n
  have h := h [one, ⟨-1, le_rfl, by norm_num⟩] (List.cons_ne_nil _ _) (by simp [one]) one (.head _)
  exact one_ne_zero (congrArg Subtype.val h)

end nary.interval_11.sum
