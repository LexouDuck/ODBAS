import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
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

theorem preassociative :
    PartialNary.Preassociative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun l m n k _ _ h v => by
    -- when the sums of m and n are not both the same, both are more than 1, and so is all the rest
    have pos (l : List {x : ℝ // 0 ≤ x ∧ x ≤ 1}) : 0 ≤ (l.map (·.1)).sum := List.sum_nonneg fun x h => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp h; exact y.2.1
    have all (m : List {x : ℝ // 0 ≤ x ∧ x ≤ 1}) : ((l ++ m ++ k).map (·.1)).sum = (l.map (·.1)).sum + (m.map (·.1)).sum + (k.map (·.1)).sum := by
      simp only [List.map_append, List.sum_append]
    show ((l ++ m ++ k).map (·.1)).sum = v.1 ↔ ((l ++ n ++ k).map (·.1)).sum = v.1
    rw [all, all]
    have pl := pos l; have pk := pos k; have pm := pos m; have pn := pos n; have v1 := v.2.2
    by_cases a : (m.map (·.1)).sum ≤ 1
    · rw [show (n.map (·.1)).sum = (m.map (·.1)).sum from (h ⟨_, pm, a⟩).mp rfl]
    · by_cases b : (n.map (·.1)).sum ≤ 1
      · rw [show (m.map (·.1)).sum = (n.map (·.1)).sum from (h ⟨_, pn, b⟩).mpr rfl]
      · exact iff_of_false (fun e => by linarith) fun e => by linarith

theorem barycentrically_associative :
    ¬ PartialNary.BarycentricallyAssociative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
    -- 1/4 and 1/4 are not the same as 1/2 and 1/2
    have k := (h [] [⟨1 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩] [] ⟨1 / 2, by norm_num⟩ (by simp) (by norm_num) ⟨1, by norm_num⟩).mp (by
      simp only [List.length_cons, List.length_nil, List.replicate, List.append_nil, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num)
    norm_num at k

theorem medial :
    PartialNary.Medial (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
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
    ¬ PartialNary.TotallySymmetric (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
    have k := (h [⟨1 / 4, by norm_num⟩] [⟨1 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩] (by simp) (by simp) (by simp) ⟨1 / 4, by norm_num⟩).mp (by simp)
    norm_num at k

theorem divisible :
    ¬ PartialNary.Divisible (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
    obtain ⟨x, k, _⟩ := h [⟨1, by norm_num⟩] [] ⟨0, by norm_num⟩
    have k : 1 + x.1 = 0 := by simpa using k
    linarith [x.2.1]

theorem cyclic :
    PartialNary.Cyclic (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun a l v => PartSum.commutative _ _ v (List.perm_append_singleton a l).symm

theorem replication_invariant :
    ¬ PartialNary.ReplicationInvariant (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
  have h := (h [one] 1 (List.cons_ne_nil _ _) one).mpr (by simp)
  norm_num [one] at h

theorem conservative :
    ¬ PartialNary.Conservative (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => closed fun l n => (h l n).imp fun _ => And.left

theorem near_unanimity :
    ¬ PartialNary.NearUnanimity (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
  have h := h one ⟨0, zero⟩ 2 0 (Nat.le_refl 2)
  norm_num [one] at h

theorem malcev :
    ¬ PartialNary.Malcev (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  fun h => by
  have h := (h one ⟨0, zero⟩).1
  norm_num [one] at h

theorem conical :
    PartialNary.Conical (fun l c => (l.map (·.1)).sum = c.1 : List {x : ℝ // 0 ≤ x ∧ x ≤ 1} → {x : ℝ // 0 ≤ x ∧ x ≤ 1} → Prop) :=
  ⟨⟨0, zero⟩, PartSum.neutral zero, fun l => by
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons a l ih =>
    intro _ k b hb
    have k : a.1 + (l.map (·.1)).sum = 0 := by simpa using k
    have p : ∀ l : List {x : ℝ // 0 ≤ x ∧ x ≤ 1}, 0 ≤ (l.map (·.1)).sum := fun l =>
      List.sum_nonneg fun x h => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp h; exact y.2.1
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Subtype.ext (by show b.1 = 0; linarith [b.2.1, p l])
    · exact ih (List.ne_nil_of_mem hb) (show (l.map (·.1)).sum = 0 by linarith [a.2.1, p l]) b hb⟩

end nary.interval_01.sum
