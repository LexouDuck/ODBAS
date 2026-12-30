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

theorem ne₁ : (∅ : ZFSet.{0}) ≠ {∅} := fun h => by
  have := ZFSet.mem_singleton.mpr (rfl : (∅ : ZFSet) = ∅)
  rw [← h] at this
  exact ZFSet.notMem_empty _ this
theorem ne₂ : (∅ : ZFSet.{0}) ≠ {{∅}} := fun h => by
  have := ZFSet.mem_singleton.mpr (rfl : ({∅} : ZFSet) = {∅})
  rw [← h] at this
  exact ZFSet.notMem_empty _ this
theorem ne₃ : ({∅} : ZFSet.{0}) ≠ {{∅}} := fun h =>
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
theorem not_subset_empty {a : ZFSet.{0}} (h : a ≠ ∅) : ¬ a ⊆ ∅ := fun s =>
  h (s.antisymm (ZFSet.empty_subset a))
theorem empty_ssubset {a : ZFSet.{0}} (h : a ≠ ∅) : ∅ ⊂ a := ⟨ZFSet.empty_subset a, not_subset_empty h⟩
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

/-- {{∅, {∅}, {{∅}}}} is outside of these eight: neither above {∅}, nor below the largest. -/
theorem outside : ¬ of true false false ⊂ {of true true true} := fun h => by
  have zero : ∀ b c, ∅ ∈ of true b c := fun b c => mem_of.mpr (.inl ⟨rfl, rfl⟩)
  have : ∅ = of true true true := ZFSet.mem_singleton.mp (h.1 (zero _ _))
  exact ZFSet.notMem_empty ∅ (this ▸ zero true true)
theorem outside' : ¬ {of true true true} ⊂ of true true true := fun h =>
  ZFSet.mem_irrefl _ (h.1 (ZFSet.mem_singleton.mpr rfl))

/-! ### Sequences of sets, made from a sequence of elements that are all different -/

/-- ∅, {∅}, {{∅}}… -/
def element : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => {element n}
theorem singleton_ne_empty (a : ZFSet.{0}) : ({a} : ZFSet) ≠ ∅ := fun h =>
  ZFSet.notMem_empty a (h ▸ ZFSet.mem_singleton.mpr rfl)
theorem element_injective : Function.Injective element := fun m n h => by
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => exact (singleton_ne_empty _ h.symm).elim
  | succ m ih => cases n with
    | zero => exact (singleton_ne_empty _ h).elim
    | succ n => rw [ih n (ZFSet.singleton_injective h)]

/-- The set of the elements whose numbers are in `s`. -/
noncomputable def numbered (s : Set ℕ) : ZFSet.{0} := ZFSet.range fun n : s => element n
theorem numbered_subset {s t : Set ℕ} : numbered s ⊆ numbered t ↔ s ⊆ t := by
  constructor
  · intro h n hn
    obtain ⟨m, hm⟩ := ZFSet.mem_range.mp (h (ZFSet.mem_range.mpr ⟨⟨n, hn⟩, rfl⟩))
    have : (m : ℕ) = n := element_injective hm
    exact this ▸ m.2
  · intro h x hx
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hx
    exact ZFSet.mem_range.mpr ⟨⟨n, h n.2⟩, rfl⟩
theorem numbered_ssubset {s t : Set ℕ} : numbered s ⊂ numbered t ↔ s ⊂ t :=
  and_congr numbered_subset numbered_subset.not

/-- {0, …, n − 1}: each one is included in the next. -/
noncomputable def growing (n : ℕ) : ZFSet.{0} := numbered {k | k < n}
/-- {n, n + 1, …}: each one is included in the previous one, without end. -/
noncomputable def shrinking (n : ℕ) : ZFSet.{0} := numbered {k | n ≤ k}
theorem growing_ssubset {m n : ℕ} (h : m < n) : growing m ⊂ growing n :=
  numbered_ssubset.mpr ⟨fun _ k => lt_trans k h, fun s => lt_irrefl m (s h)⟩
theorem shrinking_ssubset {m n : ℕ} (h : m < n) : shrinking n ⊂ shrinking m :=
  numbered_ssubset.mpr ⟨fun _ k => le_trans h.le k, fun s => not_le_of_gt h (s (le_refl m))⟩
/-- {0}, {1}, {2}…: none is included in another. -/
theorem singletons {m n : ℕ} (h : m ≠ n) : ¬ ({element m} : ZFSet) ⊆ {element n} := fun s =>
  h (element_injective (ZFSet.mem_singleton.mp (s (ZFSet.mem_singleton.mpr rfl))))

/-! ### What is too large to be a set -/

/-- Not all sets, nor as many, are the elements of a set. -/
theorem too_many {R : ZFSet.{0} → ZFSet.{0} → Prop} {a : ZFSet.{0}} (f : ZFSet.{0} → ZFSet.{0})
    (hf : Function.Injective f) (h : ∀ x, R (f x) a) : ¬ Endorelation.SetLike R := fun s => by
  obtain ⟨T, g, hg⟩ := s a
  let i : ZFSet.{0} → T := fun x => g ⟨f x, h x⟩
  have hi : Function.Injective i := fun x y e => hf (congrArg Subtype.val (hg _ _ e))
  have : Small.{0} ZFSet.{0} := small_of_injective hi
  exact ZFSet.mem_irrefl _ (ZFSet.mem_range_self (f := fun x : ZFSet.{0} => x) (ZFSet.range fun x : ZFSet.{0} => x))
/-- The subsets of a set are the elements of a set. -/
theorem few {R : ZFSet.{0} → ZFSet.{0} → Prop} (h : ∀ x a, R x a → x ⊆ a) :
    Endorelation.SetLike R := fun a =>
  ⟨Shrink.{0} a.powerset, fun x => equivShrink a.powerset ⟨x.1, ZFSet.mem_powerset.mpr (h _ _ x.2)⟩,
    fun _ _ e => Subtype.ext (Subtype.mk.inj ((equivShrink a.powerset).injective e))⟩
theorem empty_notMem (x : ZFSet.{0}) : (∅ : ZFSet) ∉ ({{x}} : ZFSet) := fun h =>
  singleton_ne_empty x (ZFSet.mem_singleton.mp h).symm
theorem double_injective : Function.Injective fun x : ZFSet.{0} => ({{x}} : ZFSet) :=
  fun _ _ h => ZFSet.singleton_injective (ZFSet.singleton_injective h)

end Odbas.Sets
