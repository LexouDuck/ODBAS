import Mathlib.SetTheory.ZFC.Basic
import Odbas.Between
import Odbas.NearMisses
import Odbas.RelationMoves
import Odbas.Sets
import Odbas.Sizes

/-! (Set, ⊃) -/

namespace endorelation.set.ssuperset
open Odbas Odbas.Sets

theorem universal : ¬ Endorelation.Universal ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem empty : ¬ Endorelation.Empty ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem identity : ¬ Endorelation.Identity ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem reflexive : ¬ Endorelation.Reflexive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false)

theorem anti_reflexive : Endorelation.AntiReflexive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun _ h => h.2 h.1

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of true false false) (of false false false)

theorem symmetric : ¬ Endorelation.Symmetric ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false false false)

theorem transitive : Endorelation.Transitive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun _ _ _ h₁ h₂ => ssubset_trans h₂ h₁

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of true true false) (of true false false) (of false false false)

theorem cotransitive : ¬ Endorelation.Cotransitive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true true false) (of false false true) (of true false false)

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false true false) (of true false true)

theorem well_founded : ¬ Endorelation.WellFounded ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  have ⟨m, _, hm⟩ := h (fun _ => True) ⟨∅, trivial⟩
  exact hm (insert m m) trivial (self_ssubset_insert m)

theorem left_total : ¬ Endorelation.LeftTotal ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => have ⟨x, hx⟩ := h ∅; not_ssubset_empty x hx

theorem left_total_except :
    Endorelation.Except.LeftTotal ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) ∅ :=
  fun a h => ⟨∅, Sets.empty_ssubset h⟩

theorem right_total : Endorelation.RightTotal ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun a => ⟨insert a a, self_ssubset_insert a⟩

theorem left_unique : ¬ Endorelation.LeftUnique ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of false true false)

theorem right_unique : ¬ Endorelation.RightUnique ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true true false) (of false false false) (of true false false)

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of true false false) (of true false false)

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of true false false) (of false false false) (of false false false)

theorem downward_directed :
    Endorelation.DownwardDirected ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun a b => ⟨insert (a ∪ b) (a ∪ b),
    lt_of_le_of_lt (subset_union_left a b) (self_ssubset_insert _),
    lt_of_le_of_lt (subset_union_right a b) (self_ssubset_insert _)⟩

theorem dense : ¬ Endorelation.Dense ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  -- nothing lies strictly between ∅ and {∅}
  have ⟨x, h₁, h₀⟩ := h {∅} ∅ ⟨ZFSet.empty_subset _, fun s =>
    ZFSet.notMem_empty _ (s (ZFSet.mem_singleton.mpr rfl))⟩
  refine h₁.2 fun y hy => ?_
  rw [ZFSet.mem_singleton.mp hy]
  by_contra n
  exact h₀.2 fun z hz => (n (ZFSet.mem_singleton.mp (h₁.1 hz) ▸ hz)).elim

theorem complete : ¬ Endorelation.Complete ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false true false)

theorem comparable : ¬ Endorelation.Comparable ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of false false false)

theorem incomparable : ¬ Endorelation.Incomparable ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of false false false) (of true false false)

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false true false)


theorem has_least : ¬ Endorelation.HasLeast ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun ⟨m, h⟩ => (h m).2 (h m).1

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun ⟨m, h⟩ => (h m).2 (h m).1

theorem has_greatest_except :
    Endorelation.Except.HasGreatest ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) ∅ :=
  ⟨∅, fun a h => Sets.empty_ssubset h⟩

theorem difunctional : ¬ Endorelation.Difunctional ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  simpa using h (of true false false) (of false false false) (of true true false) (of false true false)

theorem ferrers : ¬ Endorelation.Ferrers ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) := fun h => by
  simpa using h (of true false true) (of true false false) (of false true true) (of false true false)

theorem set_like : ¬ Endorelation.SetLike ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  too_many (a := ∅) (fun x => {x}) ZFSet.singleton_injective fun x =>
  ⟨ZFSet.empty_subset _, fun h => ZFSet.notMem_empty x (h (ZFSet.mem_singleton.mpr rfl))⟩

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h =>
  (h (of true true true) (of true true false) (of true false false) {of true true true} (by simp) (by simp)).elim outside' outside

theorem upward_directed_except :
    Endorelation.Except.UpwardDirected ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) ∅ :=
  fun a b h k => ⟨∅, Sets.empty_ssubset h, Sets.empty_ssubset k⟩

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

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  Between.infinite all ∅ _ injective fun n => ⟨ssubset_all n, empty_ssubset n⟩

theorem rigid : ¬ Endorelation.Rigid ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  (RelationMoves.sets.proper (W := (· ⊂ ·)) fun _ _ => Iff.rfl).conv.not_rigid

theorem confluent : Endorelation.Confluent ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  RelationMoves.toward (z := ∅) fun a => by
    rcases eq_or_ne a ∅ with e | n
    · exact .inl e
    · exact .inr ⟨ZFSet.empty_subset a, fun h => n (by ext x; exact ⟨fun k => h k, fun k => absurd k (ZFSet.notMem_empty x)⟩)⟩

theorem conversely_well_founded :
    ¬ Endorelation.ConverselyWellFounded ((· ⊃ ·) : ZFSet.{0} → ZFSet.{0} → Prop) :=
  fun h => by
  obtain ⟨m, ⟨n, rfl⟩, l⟩ := h (fun s => ∃ n, s = shrinking n) ⟨_, 0, rfl⟩
  exact l _ ⟨n + 1, rfl⟩ (shrinking_ssubset (Nat.lt_succ_self n))

end endorelation.set.ssuperset
