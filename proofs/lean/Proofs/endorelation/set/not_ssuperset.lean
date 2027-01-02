import Mathlib.SetTheory.ZFC.Basic
import Odbas.Between
import Odbas.RelationMoves
import Odbas.Sets
import Odbas.Sizes

/-! (Set, ⊅) -/

namespace endorelation.set.not_ssuperset
open Odbas Odbas.Sets

theorem universal : ¬ Endorelation.Universal (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem empty : ¬ Endorelation.Empty (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem identity : ¬ Endorelation.Identity (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem anti_identity : ¬ Endorelation.AntiIdentity (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem reflexive : Endorelation.Reflexive (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun _ h => h.2 h.1

theorem anti_reflexive : ¬ Endorelation.AntiReflexive (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false)

theorem coreflexive : ¬ Endorelation.Coreflexive (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem symmetric : ¬ Endorelation.Symmetric (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of false false false) (of true false false)

theorem asymmetric : ¬ Endorelation.Asymmetric (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem transitive : ¬ Endorelation.Transitive (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of true true false) (of false false true) (of true false false)

theorem anti_transitive : ¬ Endorelation.AntiTransitive (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of false false false)

theorem cotransitive : Endorelation.Cotransitive (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun a b c h => by
  by_contra n
  push Not at n
  exact h (ssubset_trans n.2 n.1)

theorem quasi_transitive : Endorelation.QuasiTransitive (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun a b c _ _ h₃ h₄ => by
  push Not at h₃ h₄
  have h := ssubset_trans h₃ h₄
  exact ⟨fun h' => h'.2 h.1, not_not.mpr h⟩

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun a b c h _ => by
  push Not at h
  exact (h.1.2 h.2.1).elim

theorem left_unique : ¬ Endorelation.LeftUnique (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of false false false) (of true false false) (of true false false)

theorem right_unique : ¬ Endorelation.RightUnique (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem left_euclidean : ¬ Endorelation.LeftEuclidean (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of true false false) (of true false false) (of false false false)

theorem right_euclidean : ¬ Endorelation.RightEuclidean (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false) (of true false false) (of false false false)

theorem downward_directed : Endorelation.DownwardDirected (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun a b => ⟨∅, not_ssubset_empty a, not_ssubset_empty b⟩

theorem comparable : Endorelation.Comparable (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun a b => by
  by_contra h
  push Not at h
  exact h.1.2 h.2.1

theorem incomparable : ¬ Endorelation.Incomparable (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem trichotomous : ¬ Endorelation.Trichotomous (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  simpa using h (of false false false) (of false false false)


theorem has_least : Endorelation.HasLeast (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  ⟨∅, not_ssubset_empty⟩

theorem has_greatest : ¬ Endorelation.HasGreatest (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun ⟨m, h⟩ => h _ (self_ssubset_insert m)

theorem set_like : ¬ Endorelation.SetLike (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  too_many (a := {∅}) (fun x => {{x}}) double_injective fun x h =>
  empty_notMem x (h.1 (ZFSet.mem_singleton.mpr rfl))

theorem ferrers : ¬ Endorelation.Ferrers (fun a b : ZFSet.{0} => ¬ a ⊃ b) := fun h => by
  simpa using h (of true true false) (of false false true) (of false true true) (of true false false)

theorem semitransitive : ¬ Endorelation.Semitransitive (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h =>
  (h (of true true true) {of true true true} (of true false false) (of true true false) outside' outside).elim (· (by simp)) (· (by simp))

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  obtain ⟨i, j, h, n⟩ := h shrinking; exact n (shrinking_ssubset h)

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  -- {0, 1, 2…} ⊃ {1, 2…} ⊃ {2…} … never ends
  obtain ⟨m, ⟨n, rfl⟩, h⟩ := h (fun x => ∃ n, shrinking n = x) ⟨_, 0, rfl⟩
  exact h _ ⟨n + 1, rfl⟩ (shrinking_ssubset n.lt_succ_self)

/-- The sets {{∅}}, {{{∅}}}…: one for each set. None has ∅ in it. -/
private def one (x : ZFSet.{0}) : ZFSet.{0} := {{x}}
private theorem one_injective : Function.Injective one := fun x y h =>
  ZFSet.singleton_injective (ZFSet.singleton_injective h)
private theorem one_ne (x : ZFSet.{0}) : ({x} : ZFSet) ≠ ∅ := fun h => ZFSet.notMem_empty x (h ▸ ZFSet.mem_singleton.mpr rfl)
private theorem not_empty_mem (x : ZFSet.{0}) : ∅ ∉ one x := fun h => one_ne x (ZFSet.mem_singleton.mp h).symm
private theorem not_sub (x : ZFSet.{0}) : ¬ {∅} ⊆ one x := fun h => not_empty_mem x (h (ZFSet.mem_singleton.mpr rfl))
private theorem not_sub_empty (x : ZFSet.{0}) : ¬ one x ⊆ ∅ := fun h => ZFSet.notMem_empty _ (h (ZFSet.mem_singleton.mpr rfl))

theorem locally_finite : ¬ Endorelation.LocallyFinite (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  Between.infinite ∅ {∅} one one_injective fun x => ⟨fun h => not_sub_empty x h.1, fun h => not_sub x h.1⟩

/-- There is always a set that is not in this one. -/
private theorem outside (u : ZFSet.{0}) : ∃ x, x ∉ u := ⟨u, ZFSet.mem_irrefl u⟩
private noncomputable def many : ℕ ↪ ZFSet.{0} := Infinite.natEmbedding ZFSet.{0}

theorem dedekind_complete : ¬ Endorelation.DedekindComplete (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  fun h => by
  -- what is not strictly in any finite set: the infinite sets, and there is no smallest one
  obtain ⟨u, hu, k⟩ := h (fun z => {x | x ∈ z}.Finite) ⟨∅, by simp⟩ ⟨ZFSet.range many, fun z hz l =>
    Set.infinite_range_of_injective many.injective (hz.subset (Set.range_subset_iff.mpr fun n => l.1 (ZFSet.mem_range.mpr ⟨n, rfl⟩)))⟩
  have inf : {x | x ∈ u}.Infinite := fun f => by
    obtain ⟨x, hx⟩ := outside u
    refine hu (insert x u) ?_ ⟨fun y hy => ZFSet.mem_insert_iff.mpr (.inr hy), fun l => hx (l (ZFSet.mem_insert_iff.mpr (.inl rfl)))⟩
    simpa [Set.insert_def] using f.insert x
  obtain ⟨x, hx⟩ := inf.nonempty
  refine k (ZFSet.sep (· ≠ x) u) (fun z hz l => ?_) ⟨fun y hy => (ZFSet.mem_sep.mp hy).1, fun l => (ZFSet.mem_sep.mp (l hx)).2 rfl⟩
  refine inf (((hz.subset fun y hy => l.1 hy : {y | y ∈ ZFSet.sep (· ≠ x) u}.Finite).insert x).subset fun y hy => ?_)
  by_cases e : y = x
  · exact .inl e
  · exact .inr (ZFSet.mem_sep.mpr ⟨hy, e⟩)

theorem rigid : ¬ Endorelation.Rigid (fun a b : ZFSet.{0} => ¬ a ⊃ b) :=
  (RelationMoves.sets.proper (W := (· ⊂ ·)) fun _ _ => Iff.rfl).conv.compl.not_rigid

end endorelation.set.not_ssuperset
