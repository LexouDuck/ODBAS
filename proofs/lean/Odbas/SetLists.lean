import Odbas.PartialNary
import Odbas.SetOperations

/-! The intersection, and the disjoint union, of any number of sets. -/

namespace Odbas.Sets

/-! ### ⋂

Without any sets, there is no result: each set would be an element of it. -/

/-- `c` is the intersection of the sets in `l`. -/
abbrev Inter (l : List ZFSet.{0}) (c : ZFSet.{0}) : Prop := l ≠ [] ∧ ∀ x, x ∈ c ↔ ∀ a ∈ l, x ∈ a

namespace Inter
open PartialNary

theorem closed : Closed Inter := fun l h => by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨ZFSet.sep (fun x => ∀ b ∈ l, x ∈ b) a, h, fun x => by
      rw [ZFSet.mem_sep, List.forall_mem_cons]⟩
theorem unique {l : List ZFSet.{0}} {c d : ZFSet.{0}} (h : Inter l c) (k : Inter l d) : c = d :=
  ZFSet.ext fun x => (h.2 x).trans (k.2 x).symm
theorem two (a b c : ZFSet.{0}) : Inter [a, b] c ↔ a ∩ b = c := by
  refine ⟨fun h => ZFSet.ext fun x => ?_, ?_⟩
  · rw [h.2, ZFSet.mem_inter]; simp
  · rintro rfl; exact ⟨by simp, fun x => by rw [ZFSet.mem_inter]; simp⟩
theorem wellDefined : WellDefined Inter := fun _ _ _ _ h k m => unique (h ▸ k) m
theorem not_neutral (e : ZFSet.{0}) : ¬ Neutral Inter e := fun h =>
  inter_not_neutral e fun a => (two e a a).mp (h.1 a).2
theorem not_unital : ¬ Unital Inter := fun ⟨e, h, _⟩ => not_neutral e h
theorem not_inversible : ¬ Inversible Inter := fun ⟨e, h, _⟩ => not_neutral e h
theorem not_anticommutative : ¬ Anticommutative Inter := fun ⟨e, h, _⟩ => not_neutral e h
theorem not_cancellative : ¬ Cancellative Inter := fun h =>
  singleton_ne_empty ∅ (h [∅] [] {∅} ∅ ∅ ((two _ _ _).mpr (by ext; simp)) ((two _ _ _).mpr (by ext; simp)))
theorem associative : Associative Inter := fun l m k v n => by
  constructor
  · rintro ⟨x, h, _, i⟩
    refine ⟨by simp [n], fun y => (i y).trans ?_⟩
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, h.2, and_assoc]
  · rintro ⟨_, i⟩
    obtain ⟨x, h⟩ := closed m n
    refine ⟨x, h, by simp, fun y => (i y).trans ?_⟩
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, h.2, and_assoc]
theorem flexible : Flexible Inter := fun a b v => by
  simp only [two, exists_eq_left']
  rw [show a ∩ b ∩ a = a ∩ (b ∩ a) by ext; simp; tauto]
theorem commutative : Commutative Inter := fun l m v h => by
  have : l ≠ [] ↔ m ≠ [] := not_congr (by rw [← List.length_eq_zero_iff, h.length_eq, List.length_eq_zero_iff])
  simp only [Inter, this, h.mem_iff]
theorem absorbant : Absorbant Inter := ⟨∅, fun _ h => ⟨List.ne_nil_of_mem h, fun x =>
  ⟨fun k => absurd k (ZFSet.notMem_empty x), fun k => k ∅ h⟩⟩⟩
theorem idempotent : Idempotent Inter := fun a n => ⟨by simp, fun x => by simp [List.mem_replicate]⟩
end Inter

/-! ### ∐ -/

/-- The elements of the sets in `l`, each in a pair with a mark which tells the set it comes from: ∅ for
the first one, then {∅}, {{∅}}, … -/
noncomputable def marked (i : ℕ) : List ZFSet.{0} → ZFSet.{0}
  | [] => ∅
  | a :: l => ZFSet.prod {element i} a ∪ marked (i + 1) l
noncomputable def disjoint : List ZFSet.{0} → ZFSet.{0} := marked 0

namespace Disjoint
open Nary

theorem mem_marked {k i : ℕ} {y : ZFSet.{0}} {l : List ZFSet.{0}} :
    ZFSet.pair (element k) y ∈ marked i l ↔ ∃ j, k = i + j ∧ ∃ a, l[j]? = some a ∧ y ∈ a := by
  induction l generalizing i with
  | nil => simp [marked]
  | cons a l ih =>
    rw [marked, ZFSet.mem_union, ZFSet.pair_mem_prod, ZFSet.mem_singleton, element_injective.eq_iff, ih]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨j, rfl, h⟩)
      exacts [⟨0, rfl, a, rfl, h⟩, ⟨j + 1, by omega, by simpa using h⟩]
    · rintro ⟨_ | j, rfl, h⟩
      exacts [.inl ⟨rfl, by simpa using h⟩, .inr ⟨j, by omega, by simpa using h⟩]
/-- The element `y` of the set number `k`. -/
theorem mem {k : ℕ} {y : ZFSet.{0}} {l : List ZFSet.{0}} :
    ZFSet.pair (element k) y ∈ disjoint l ↔ ∃ a, l[k]? = some a ∧ y ∈ a := by
  rw [disjoint, mem_marked]; simp
theorem pairs {i : ℕ} {x : ZFSet.{0}} {l : List ZFSet.{0}} (h : x ∈ marked i l) : ∃ m y, x = ZFSet.pair m y := by
  induction l generalizing i with
  | nil => exact absurd h (ZFSet.notMem_empty x)
  | cons a l ih =>
    rcases ZFSet.mem_union.mp h with h | h
    · obtain ⟨m, _, y, _, e⟩ := ZFSet.mem_prod.mp h; exact ⟨m, y, e⟩
    · exact ih h
/-- A pair always has elements. -/
theorem not_empty_mem (l : List ZFSet.{0}) : ∅ ∉ disjoint l := fun h => by
  obtain ⟨m, y, e⟩ := pairs h
  have : ({m} : ZFSet) ∈ ZFSet.pair m y := by simp [ZFSet.pair]
  rw [← e] at this; exact ZFSet.notMem_empty _ this
theorem ne_one (l : List ZFSet.{0}) : disjoint l ≠ {∅} := fun h => not_empty_mem l (h ▸ mem_self)

theorem closed : Closed disjoint := fun _ _ => ⟨_, rfl⟩
theorem wellDefined : WellDefined disjoint := fun _ _ h => by rw [h]
theorem not_neutral (e : ZFSet.{0}) : ¬ Neutral disjoint e := fun h => ne_one _ (h.1 {∅}).1
theorem not_unital : ¬ Unital disjoint := fun ⟨e, h, _⟩ => not_neutral e h
theorem not_inversible : ¬ Inversible disjoint := fun ⟨e, h, _⟩ => not_neutral e h
theorem not_anticommutative : ¬ Anticommutative disjoint := fun ⟨e, h, _⟩ => not_neutral e h
theorem cancellative : Cancellative disjoint := fun l m a b h => ZFSet.ext fun x => by
  have k : ZFSet.pair (element l.length) x ∈ disjoint (l ++ a :: m) ↔
      ZFSet.pair (element l.length) x ∈ disjoint (l ++ b :: m) := by rw [h]
  simpa [mem] using k
theorem not_associative : ¬ Associative disjoint := fun h => by
  have e := h [] [{∅}] [] (by simp)
  have k : ZFSet.pair (element 0) ∅ ∈ disjoint [{∅}] := mem.mpr ⟨_, rfl, mem_self⟩
  have k : ZFSet.pair (element 0) ∅ ∈ disjoint [disjoint [{∅}]] := by rw [show disjoint [disjoint [{∅}]] = _ from e]; exact k
  obtain ⟨a, i, j⟩ := mem.mp k
  cases i; exact not_empty_mem _ j
theorem not_flexible : ¬ Flexible disjoint := fun h => by
  -- on the right side, an element ∅ has the mark 0
  have k : ZFSet.pair (element 0) ∅ ∈ disjoint [{∅}, disjoint [∅, {∅}]] := mem.mpr ⟨_, rfl, mem_self⟩
  rw [← h {∅} ∅] at k
  obtain ⟨a, i, j⟩ := mem.mp k
  cases i; exact not_empty_mem _ j
theorem not_commutative : ¬ Commutative disjoint := fun h => by
  have k : ZFSet.pair (element 0) ∅ ∈ disjoint [{∅}, ∅] := mem.mpr ⟨_, rfl, mem_self⟩
  rw [h _ _ (List.Perm.swap ∅ {∅} [])] at k
  obtain ⟨a, i, j⟩ := mem.mp k
  cases i; exact ZFSet.notMem_empty _ j
theorem not_absorbant : ¬ Absorbant disjoint := fun ⟨z, h⟩ => by
  -- with {∅} in the second place, there is an element with the mark 1, and with z alone there is none
  have k : ZFSet.pair (element 1) ∅ ∈ disjoint [z, {∅}] := mem.mpr ⟨_, rfl, mem_self⟩
  rw [h [z, {∅}] (by simp), ← h [z] (by simp)] at k
  obtain ⟨a, i, _⟩ := mem.mp k
  cases i
theorem not_idempotent : ¬ Idempotent disjoint := fun h => ne_one _ (h {∅} 0)
end Disjoint

end Odbas.Sets
