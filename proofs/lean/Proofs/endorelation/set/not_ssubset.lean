import Mathlib.SetTheory.ZFC.Basic
import Odbas.Between
import Odbas.RelationMoves
import Odbas.Sets
import Odbas.Sizes

/-! (Set, ⊄) -/

namespace endorelation.set.not_ssubset
open Odbas Odbas.Sets

theorem universal : ¬ Endorelation.Universal (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem empty : ¬ Endorelation.Empty (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem identity : ¬ Endorelation.Identity (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem anti_identity : ¬ Endorelation.AntiIdentity (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem reflexive : Endorelation.Reflexive (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun _ h => h.2 h.1

theorem anti_reflexive : ¬ Endorelation.AntiReflexive (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false)

theorem coreflexive : ¬ Endorelation.Coreflexive (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem symmetric : ¬ Endorelation.Symmetric (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem asymmetric : ¬ Endorelation.Asymmetric (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem transitive : ¬ Endorelation.Transitive (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of true false false) (of false true false) (of true false true)

theorem anti_transitive : ¬ Endorelation.AntiTransitive (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of false false false)

theorem cotransitive : Endorelation.Cotransitive (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun a b c h => by
  by_contra n
  push Not at n
  exact h (ssubset_trans n.1 n.2)

theorem quasi_transitive : Endorelation.QuasiTransitive (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun a b c _ _ h₃ h₄ => by
  push Not at h₃ h₄
  have h := ssubset_trans h₄ h₃
  exact ⟨fun h' => h'.2 h.1, not_not.mpr h⟩

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun a b c h _ => by
  push Not at h
  exact (h.1.2 h.2.1).elim

theorem left_unique : ¬ Endorelation.LeftUnique (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem right_unique : ¬ Endorelation.RightUnique (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem left_euclidean : ¬ Endorelation.LeftEuclidean (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem right_euclidean : ¬ Endorelation.RightEuclidean (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of true false false)

theorem downward_directed : Endorelation.DownwardDirected (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun a b => ⟨{a, b}, fun h => not_subset_self {a, b} (by simp) h.1,
    fun h => not_subset_self {a, b} (by simp) h.1⟩

theorem comparable : Endorelation.Comparable (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun a b => by
  by_contra h
  push Not at h
  exact h.1.2 h.2.1

theorem incomparable : ¬ Endorelation.Incomparable (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem trichotomous : ¬ Endorelation.Trichotomous (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)


theorem has_least : ¬ Endorelation.HasLeast (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun ⟨m, h⟩ => h _ (self_ssubset_insert m)

theorem has_greatest : Endorelation.HasGreatest (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  ⟨∅, not_ssubset_empty⟩

theorem set_like : ¬ Endorelation.SetLike (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  too_many (a := ∅) id Function.injective_id not_ssubset_empty

theorem ferrers : ¬ Endorelation.Ferrers (fun a b : ZFSet.{0} => ¬ a ⊂ b) := fun h => by
  simpa using h (of true false false) (of false true true) (of false false true) (of true true false)

theorem semitransitive : ¬ Endorelation.Semitransitive (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h =>
  (h (of true false false) {of true true true} (of true true true) (of true true false) outside outside').elim (· (by simp)) (· (by simp))

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  obtain ⟨i, j, h, n⟩ := h growing; exact n (growing_ssubset h)

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  -- {} ⊂ {0} ⊂ {0, 1} ⊂ … never ends
  obtain ⟨m, ⟨n, rfl⟩, h⟩ := h (fun x => ∃ n, growing n = x) ⟨_, 0, rfl⟩
  exact h _ ⟨n + 1, rfl⟩ (growing_ssubset n.lt_succ_self)

/-- The sets {{∅}}, {{{∅}}}…: one for each set. None has ∅ in it. -/
private def one (x : ZFSet.{0}) : ZFSet.{0} := {{x}}
private theorem one_injective : Function.Injective one := fun x y h =>
  ZFSet.singleton_injective (ZFSet.singleton_injective h)
private theorem one_ne (x : ZFSet.{0}) : ({x} : ZFSet) ≠ ∅ := fun h => ZFSet.notMem_empty x (h ▸ ZFSet.mem_singleton.mpr rfl)
private theorem not_empty_mem (x : ZFSet.{0}) : ∅ ∉ one x := fun h => one_ne x (ZFSet.mem_singleton.mp h).symm
private theorem not_sub (x : ZFSet.{0}) : ¬ {∅} ⊆ one x := fun h => not_empty_mem x (h (ZFSet.mem_singleton.mpr rfl))
private theorem not_sub_empty (x : ZFSet.{0}) : ¬ one x ⊆ ∅ := fun h => ZFSet.notMem_empty _ (h (ZFSet.mem_singleton.mpr rfl))

theorem locally_finite : ¬ Endorelation.LocallyFinite (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  Between.infinite {∅} ∅ one one_injective fun x => ⟨fun h => not_sub x h.1, fun h => not_sub_empty x h.1⟩

/-- There is always a set that is not in this one. -/
private theorem outside (u : ZFSet.{0}) : ∃ x, x ∉ u := ⟨u, ZFSet.mem_irrefl u⟩
private noncomputable def many : ℕ ↪ ZFSet.{0} := Infinite.natEmbedding ZFSet.{0}
/-- Endlessly many sets, without the first n. -/
private noncomputable def tail (n : ℕ) : ZFSet.{0} := ZFSet.range fun m => many (n + m)
private theorem mem_tail {n : ℕ} {x : ZFSet.{0}} : x ∈ tail n ↔ ∃ m, n ≤ m ∧ x = many m := by
  rw [tail, ZFSet.mem_range]
  exact ⟨fun ⟨m, e⟩ => ⟨n + m, Nat.le_add_right _ _, e.symm⟩, fun ⟨m, h, e⟩ => ⟨m - n, by rw [e]; congr 1; omega⟩⟩

theorem dedekind_complete : ¬ Endorelation.DedekindComplete (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  fun h => by
  -- what comes after a set without its first elements: all sets that do not have nearly all of them
  have sub {n u} (h : tail n ⊆ u) : tail (n + 1) ⊂ u := by
    refine ⟨fun x hx => ?_, fun k => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := mem_tail.mp hx; exact h (mem_tail.mpr ⟨m, by omega, rfl⟩)
    · obtain ⟨m, hm, e⟩ := mem_tail.mp (k (h (mem_tail.mpr ⟨n, le_rfl, rfl⟩)))
      have := many.injective e; omega
  obtain ⟨u, hu, k⟩ := h (fun z => ∃ n, z = tail n) ⟨_, 0, rfl⟩
    ⟨∅, fun z ⟨n, e⟩ l => ZFSet.notMem_empty (many n) (l.1 (e ▸ mem_tail.mpr ⟨n, le_rfl, rfl⟩))⟩
  obtain ⟨x, hx⟩ := outside (u ∪ tail 0)
  rw [ZFSet.mem_union, not_or] at hx
  refine k (insert x u) ?_ ⟨fun y hy => ZFSet.mem_insert_iff.mpr (.inr hy), fun l => hx.1 (l (ZFSet.mem_insert_iff.mpr (.inl rfl)))⟩
  rintro z ⟨n, rfl⟩ l
  refine hu _ ⟨n + 1, rfl⟩ (sub fun y hy => ?_)
  rcases ZFSet.mem_insert_iff.mp (l.1 hy) with rfl | h
  · obtain ⟨m, _, e⟩ := mem_tail.mp hy; exact absurd (mem_tail.mpr ⟨m, Nat.zero_le _, e⟩) hx.2
  · exact h

theorem rigid : ¬ Endorelation.Rigid (fun a b : ZFSet.{0} => ¬ a ⊂ b) :=
  (RelationMoves.sets.proper (W := (· ⊂ ·)) fun _ _ => Iff.rfl).compl.not_rigid

end endorelation.set.not_ssubset
