import Mathlib.Tactic.Tauto
import Odbas.BooleanLattices
import Odbas.FiniteCofinite
import Odbas.RelationMoves
import Odbas.Symmetries

/-! What the proofs about finite and cofinite sets of numbers share. -/

namespace Odbas.FiniteCofinite
open Relations

theorem ne : (⊥ : FiniteCofinite) ≠ ⊤ := fun h => by
  have : (0 : ℕ) ∈ (⊥ : Set ℕ) := by rw [show (⊥ : Set ℕ) = ⊤ from congrArg Subtype.val h]; trivial
  exact this
theorem ne' : (⊤ : FiniteCofinite) ≠ ⊥ := ne.symm

/-- {n} -/
def single (n : ℕ) : FiniteCofinite := ⟨{n}, .inl (Set.finite_singleton n)⟩
/-- {n, n + 1, …} -/
def from_ (n : ℕ) : FiniteCofinite := ⟨{k | n ≤ k}, .inr ((Set.finite_lt_nat n).subset fun k h => Set.mem_setOf.mpr (lt_of_not_ge h))⟩
/-- {0, 1, …, n − 1} -/
def under (n : ℕ) : FiniteCofinite := ⟨{k | k < n}, .inl (Set.finite_lt_nat n)⟩

theorem mem_sup (a b : FiniteCofinite) (x : ℕ) : x ∈ (a ⊔ b).1 ↔ x ∈ a.1 ∨ x ∈ b.1 := Iff.rfl
theorem mem_inf (a b : FiniteCofinite) (x : ℕ) : x ∈ (a ⊓ b).1 ↔ x ∈ a.1 ∧ x ∈ b.1 := Iff.rfl
theorem mem_compl (a : FiniteCofinite) (x : ℕ) : x ∈ (aᶜ).1 ↔ ¬ x ∈ a.1 := Iff.rfl
theorem mem_diff (a b : FiniteCofinite) (x : ℕ) : x ∈ (a \ b).1 ↔ x ∈ a.1 ∧ ¬ x ∈ b.1 := by rw [sdiff_eq]; exact Iff.rfl
theorem mem_symmDiff (a b : FiniteCofinite) (x : ℕ) : x ∈ (symmDiff a b).1 ↔ x ∈ a.1 ∧ ¬ x ∈ b.1 ∨ x ∈ b.1 ∧ ¬ x ∈ a.1 := by
  rw [symmDiff, mem_sup, mem_diff, mem_diff]
theorem ext {a b : FiniteCofinite} (h : ∀ x, x ∈ a.1 ↔ x ∈ b.1) : a = b := Subtype.ext (Set.ext h)
theorem le_iff {a b : FiniteCofinite} : a ≤ b ↔ ∀ x, x ∈ a.1 → x ∈ b.1 := Iff.rfl

theorem single_ne_bot (n : ℕ) : single n ≠ ⊥ := fun h => by
  have : n ∈ (⊥ : Set ℕ) := by rw [show (⊥ : Set ℕ) = {n} from (congrArg Subtype.val h).symm]; rfl
  exact this
theorem single_ne_top (n : ℕ) : single n ≠ ⊤ := fun h => by
  have : n + 1 ∈ ({n} : Set ℕ) := by rw [show ({n} : Set ℕ) = ⊤ from congrArg Subtype.val h]; trivial
  exact absurd this (by simp)
theorem single_le {m n : ℕ} : single m ≤ single n ↔ m = n := ⟨fun h => h (rfl : m ∈ ({m} : Set ℕ)), fun h => h ▸ le_rfl⟩
theorem zero_one : ¬ single 0 ≤ single 1 := fun h => absurd (single_le.mp h) (by decide)
theorem one_zero : ¬ single 1 ≤ single 0 := fun h => absurd (single_le.mp h) (by decide)
theorem chain : Chain ((· < ·) : FiniteCofinite → FiniteCofinite → Prop) := Bounded.Strict.chain (single_ne_bot 0) (single_ne_top 0)

/-- 0 and 1 change places. -/
def swap (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 0 else k
theorem swap_swap (k : ℕ) : swap (swap k) = k := by unfold swap; split_ifs <;> first | omega | simp_all
def moved (a : FiniteCofinite) : FiniteCofinite := ⟨{k | swap k ∈ a.1}, by
  have inj : Function.Injective swap := fun a b h => by rw [← swap_swap a, h, swap_swap]
  exact a.2.imp (fun h => h.preimage inj.injOn) fun h => h.preimage inj.injOn⟩
theorem moved_moved (a : FiniteCofinite) : moved (moved a) = a := ext fun x => by
  show swap (swap x) ∈ a.1 ↔ _; rw [swap_swap]
theorem moved_single : moved (single 0) ≠ single 0 := fun h => by
  have : (1 : ℕ) ∈ (moved (single 0)).1 := (rfl : swap 1 = 0)
  rw [h] at this; exact absurd this (by show ¬ (1 : ℕ) = 0; decide)

/-- The even numbers, one by one, have no least upper bound: one can always take away an odd number. -/
theorem not_complete : ¬ Endorelation.DedekindComplete ((· ≤ ·) : FiniteCofinite → FiniteCofinite → Prop) := fun h => by
  obtain ⟨s, above, least⟩ := h (fun a => ∃ n, a = single (2 * n)) ⟨_, 0, rfl⟩ ⟨⊤, fun _ _ => le_top⟩
  have even (n : ℕ) : 2 * n ∈ s.1 := above _ ⟨n, rfl⟩ (rfl : 2 * n ∈ ({2 * n} : Set ℕ))
  have odd : ∃ n, 2 * n + 1 ∈ s.1 := by
    rcases s.2 with f | f
    · exact absurd f (Set.infinite_of_injective_forall_mem (f := fun n => 2 * n) (fun a b e => by simpa using e) even)
    · by_contra k
      exact absurd f (Set.infinite_of_injective_forall_mem (f := fun n => 2 * n + 1) (fun a b e => by simpa using e) fun n m => k ⟨n, m⟩)
  obtain ⟨n, o⟩ := odd
  have := least (s \ single (2 * n + 1)) (by
    rintro _ ⟨k, rfl⟩ x rfl
    exact (mem_diff _ _ _).mpr ⟨even k, fun e : 2 * k = 2 * n + 1 => by omega⟩)
  exact ((mem_diff _ _ _).mp (this o)).2 rfl
theorem descends (n : ℕ) : from_ (n + 1) < from_ n :=
  lt_of_le_not_ge (le_iff.mpr fun k (h : n + 1 ≤ k) => show n ≤ k by omega) fun h =>
    absurd (show n + 1 ≤ n from le_iff.mp h n (show n ≤ n from le_rfl)) (by omega)
theorem climbs (n : ℕ) : under n < under (n + 1) :=
  lt_of_le_not_ge (le_iff.mpr fun k (h : k < n) => show k < n + 1 by omega) fun h =>
    absurd (show n < n from le_iff.mp h n (show n < n + 1 by omega)) (by omega)

/-- A list of numbers, as one of these sets. Lean can compare them by itself. -/
def listed (s : Finset ℕ) : FiniteCofinite := ⟨↑s, .inl s.finite_toSet⟩
theorem listed_le {s t : Finset ℕ} : listed s ≤ listed t ↔ s ⊆ t := Finset.coe_subset
theorem listed_lt {s t : Finset ℕ} : listed s < listed t ↔ s ⊂ t := by
  rw [lt_iff_le_not_ge, listed_le, listed_le]; rfl
theorem listed_eq {s t : Finset ℕ} : listed s = listed t ↔ s = t := by rw [le_antisymm_iff, listed_le, listed_le, ← subset_antisymm_iff]
theorem nothing_between : ¬ ∃ x, listed ∅ < x ∧ x < listed {0} := fun ⟨x, h, k⟩ => by
  refine h.not_ge (le_iff.mpr fun y m => absurd k.le fun l => ?_)
  have e : y = 0 := by simpa [listed] using le_iff.mp l y m
  exact k.not_ge (le_iff.mpr fun z n => by obtain rfl : z = 0 := by simpa [listed] using n
                                           exact e ▸ m)

/-- Compares such lists. -/
macro "compare_lists" : tactic => `(tactic| (simp only [listed_lt, listed_le, listed_eq, ne_eq]; decide))

/-- Proves an equality of sets by looking at each number. -/
macro "each_number" : tactic => `(tactic| (
  (repeat intro); refine ext fun x => ?_
  simp only [mem_sup, mem_inf, mem_compl, mem_diff, mem_symmDiff] at *; tauto))

end Odbas.FiniteCofinite
