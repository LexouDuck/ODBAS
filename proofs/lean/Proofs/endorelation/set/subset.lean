import Mathlib.SetTheory.ZFC.Basic
import Odbas.Between
import Odbas.RelationMoves
import Odbas.Sets
import Odbas.Sizes

/-! (Set, ⊆) -/

namespace endorelation.set.subset
open Odbas Odbas.Sets

theorem universal : ¬ Endorelation.Universal ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem empty : ¬ Endorelation.Empty ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem identity : ¬ Endorelation.Identity ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem reflexive : Endorelation.Reflexive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun _ => subset_rfl

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false)

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem symmetric : ¬ Endorelation.Symmetric ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun _ _ => subset_antisymm

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of false false false) (of false false false)

theorem transitive : Endorelation.Transitive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun _ _ _ => subset_trans

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of false false false) (of false false false) (of false false false)

theorem cotransitive : ¬ Endorelation.Cotransitive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false true false) (of true false false)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false true false) (of true false false)

theorem left_unique : ¬ Endorelation.LeftUnique ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of true false false) (of true false false)

theorem right_unique : ¬ Endorelation.RightUnique ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false) (of true false false)

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of true false false) (of false false false)

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of false false false) (of true false false) (of false false false)

theorem downward_directed :
    Endorelation.DownwardDirected ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun a b => ⟨∅, ZFSet.empty_subset a, ZFSet.empty_subset b⟩

theorem complete : ¬ Endorelation.Complete ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem comparable : ¬ Endorelation.Comparable ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem incomparable : ¬ Endorelation.Incomparable ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false)


theorem has_least : Endorelation.HasLeast ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  ⟨∅, ZFSet.empty_subset⟩

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun ⟨m, h⟩ => (self_ssubset_insert m).2 (h _)

theorem upward_directed : Endorelation.UpwardDirected ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun a b => ⟨a ∪ b, subset_union_left a b, subset_union_right a b⟩

theorem set_like : Endorelation.SetLike ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  few fun _ _ h => h

theorem ferrers : ¬ Endorelation.Ferrers ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of true false false) (of true false false) (of false true false) (of false true false)

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of true false false) (of true false false) (of false true false)

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  obtain ⟨i, j, h, s⟩ := h fun n => {element n}; exact singletons h.ne s

/-- Endlessly many elements, all in one set. -/
private noncomputable def many : ℕ ↪ ZFSet.{0} := Infinite.natEmbedding ZFSet.{0}
private noncomputable def all : ZFSet.{0} := ZFSet.range many
private theorem mem (n : ℕ) : many n ∈ all := ZFSet.mem_range.mpr ⟨n, rfl⟩
private theorem single (n : ℕ) : {many n} ⊆ all := fun _ h => ZFSet.mem_singleton.mp h ▸ mem n
private theorem injective : Function.Injective fun n => ({many n} : ZFSet) := fun _ _ h =>
  many.injective (ZFSet.singleton_injective h)
private theorem empty_ssubset (n : ℕ) : ∅ ⊂ ({many n} : ZFSet) :=
  ⟨ZFSet.empty_subset _, fun h => ZFSet.notMem_empty _ (h (ZFSet.mem_singleton.mpr rfl))⟩
private theorem ssubset_all (n : ℕ) : {many n} ⊂ all :=
  ⟨single n, fun h => absurd (many.injective (ZFSet.mem_singleton.mp (h (mem (n + 1))))) (by omega)⟩

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Between.infinite ∅ all _ injective fun n => ⟨ZFSet.empty_subset _, single n⟩

theorem dedekind_complete : Endorelation.DedekindComplete ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun Z _ ⟨u, hu⟩ =>
    -- what is in one of them
    ⟨ZFSet.sep (fun x => ∃ z, Z z ∧ x ∈ z) u, fun z hz _ h => ZFSet.mem_sep.mpr ⟨hu z hz h, z, hz, h⟩,
      fun _ hv _ h => (ZFSet.mem_sep.mp h).2.elim fun z ⟨hz, m⟩ => hv z hz m⟩

theorem rigid : ¬ Endorelation.Rigid ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  RelationMoves.sets.not_rigid

theorem has_joins : Endorelation.HasJoins ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun a b => ⟨a ∪ b, fun _ h => ZFSet.mem_union.mpr (.inl h), fun _ h => ZFSet.mem_union.mpr (.inr h), fun _ p q x h => (ZFSet.mem_union.mp h).elim (p ·) (q ·)⟩

theorem has_meets : Endorelation.HasMeets ((· ⊆ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun a b => ⟨a ∩ b, fun _ h => (ZFSet.mem_inter.mp h).1, fun _ h => (ZFSet.mem_inter.mp h).2, fun _ p q x h => ZFSet.mem_inter.mpr ⟨p h, q h⟩⟩

end endorelation.set.subset
