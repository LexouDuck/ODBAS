import Mathlib.SetTheory.ZFC.Basic
import Odbas.Endorelation

/-! What the proofs about inclusion share. Set, the class of all sets, is Mathlib's `ZFSet`. -/

namespace Odbas.Sets

/-- Enough sets for every counterexample: the subsets of {∅, {∅}, {{∅}}}. `of true false true`
is {∅, {{∅}}}. -/
def of (a b c : Bool) : ZFSet.{0} :=
  ZFSet.sep (fun x => (x = ∅ ∧ a) ∨ (x = {∅} ∧ b) ∨ (x = {{∅}} ∧ c)) {∅, {∅}, {{∅}}}

theorem mem_of {a b c : Bool} {x : ZFSet} :
    x ∈ of a b c ↔ (x = ∅ ∧ a) ∨ (x = {∅} ∧ b) ∨ (x = {{∅}} ∧ c) := by
  simp only [of, ZFSet.mem_sep, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  tauto

private theorem ne₁ : (∅ : ZFSet.{0}) ≠ {∅} := fun h => by
  have := ZFSet.mem_singleton.mpr (rfl : (∅ : ZFSet) = ∅)
  rw [← h] at this
  exact ZFSet.notMem_empty _ this
private theorem ne₂ : (∅ : ZFSet.{0}) ≠ {{∅}} := fun h => by
  have := ZFSet.mem_singleton.mpr (rfl : ({∅} : ZFSet) = {∅})
  rw [← h] at this
  exact ZFSet.notMem_empty _ this
private theorem ne₃ : ({∅} : ZFSet.{0}) ≠ {{∅}} := fun h =>
  ne₁ (ZFSet.singleton_injective h)

@[simp] theorem of_subset {a b c a' b' c' : Bool} :
    of a b c ⊆ of a' b' c' ↔ (a → a') ∧ (b → b') ∧ (c → c') := by
  constructor
  · intro h
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simpa [mem_of, ne₁, ne₂] using h (mem_of.mpr (.inl ⟨rfl, t⟩))
    · simpa [mem_of, ne₁, ne₁.symm, ne₃] using h (mem_of.mpr (.inr (.inl ⟨rfl, t⟩)))
    · simpa [mem_of, ne₂.symm, ne₃.symm] using h (mem_of.mpr (.inr (.inr ⟨rfl, t⟩)))
  · rintro ⟨ha, hb, hc⟩ x hx
    rw [mem_of] at hx ⊢
    tauto

@[simp] theorem of_ssubset {a b c a' b' c' : Bool} : of a b c ⊂ of a' b' c' ↔
    ((a → a') ∧ (b → b') ∧ (c → c')) ∧ ¬ ((a' → a) ∧ (b' → b) ∧ (c' → c)) := by
  rw [← of_subset, ← of_subset]; exact Iff.rfl

@[simp] theorem of_inj {a b c a' b' c' : Bool} :
    of a b c = of a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h₁ := of_subset.mp h.le
    have h₂ := of_subset.mp h.ge
    exact ⟨Bool.eq_iff_iff.mpr ⟨h₁.1, h₂.1⟩, Bool.eq_iff_iff.mpr ⟨h₁.2.1, h₂.2.1⟩,
      Bool.eq_iff_iff.mpr ⟨h₁.2.2, h₂.2.2⟩⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

variable (x y : ZFSet.{0})

theorem self_ssubset_insert : x ⊂ insert x x :=
  ⟨fun _ h => ZFSet.mem_insert_of_mem _ h, fun h => ZFSet.mem_irrefl x (h (ZFSet.mem_insert _ _))⟩
theorem not_ssubset_empty : ¬ x ⊂ ∅ := fun h => h.2 (ZFSet.empty_subset x)
/-- A set that has a as an element is not included in a. -/
theorem not_subset_self {a : ZFSet.{0}} (h : a ∈ x) : ¬ x ⊆ a :=
  fun s => ZFSet.mem_irrefl a (s h)
theorem subset_union_left : x ⊆ x ∪ y := fun _ h => ZFSet.mem_union.mpr (.inl h)
theorem subset_union_right : y ⊆ x ∪ y := fun _ h => ZFSet.mem_union.mpr (.inr h)

/-- If a ⊈ b, there is an x between them: a ⊈ x and x ⊈ b. -/
theorem exists_between {a b : ZFSet.{0}} (h : ¬ a ⊆ b) : ∃ x, ¬ a ⊆ x ∧ ¬ x ⊆ b := by
  -- {b} will do, unless a = {b}, and then {b ∪ {b}} does
  by_cases s : a ⊆ {b}
  · refine ⟨{insert b b}, fun t => ?_, fun t => ?_⟩
    · obtain ⟨y, hy⟩ : ∃ y, y ∈ a := by
        by_contra none
        exact h fun y hy => (none ⟨y, hy⟩).elim
      have : b = insert b b := (ZFSet.mem_singleton.mp (s hy)).symm.trans (ZFSet.mem_singleton.mp (t hy))
      exact (self_ssubset_insert b).2 this.ge
    · have : insert b b ∈ b := t (ZFSet.mem_singleton.mpr rfl)
      exact ZFSet.mem_asymm this (ZFSet.mem_insert b b)
  · exact ⟨{b}, s, fun t => ZFSet.mem_irrefl b (t (ZFSet.mem_singleton.mpr rfl))⟩

end Odbas.Sets
