import Mathlib.Tactic.Tauto
import Odbas.Between
import Odbas.Complete
import Odbas.RelationMoves
import Odbas.Subsets

/-! (𝒫(X), ⊆) -/

namespace endorelation.powerset.subset
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem universal :
    ¬ ∀ (X : Type), Endorelation.Universal ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem empty : ¬ ∀ (X : Type), Endorelation.Empty ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem identity : ¬ ∀ (X : Type), Endorelation.Identity ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem anti_identity :
    ¬ ∀ (X : Type), Endorelation.AntiIdentity ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem reflexive : Endorelation.Reflexive ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem anti_reflexive :
    ¬ ∀ (X : Type), Endorelation.AntiReflexive ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem coreflexive :
    ¬ ∀ (X : Type), Endorelation.Coreflexive ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem anti_coreflexive :
    ¬ ∀ (X : Type), Endorelation.AntiCoreflexive ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem symmetric :
    ¬ ∀ (X : Type), Endorelation.Symmetric ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem asymmetric :
    ¬ ∀ (X : Type), Endorelation.Asymmetric ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem anti_symmetric : Endorelation.AntiSymmetric ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem anti_asymmetric :
    ¬ ∀ (X : Type), Endorelation.AntiAsymmetric ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem transitive : Endorelation.Transitive ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem anti_transitive :
    ¬ ∀ (X : Type), Endorelation.AntiTransitive ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem cotransitive :
    ¬ ∀ (X : Type), Endorelation.Cotransitive ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem transitivity_of_incomparability :
    ¬ ∀ (X : Type), Endorelation.TransitivityOfIncomparability ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem well_founded :
    ¬ ∀ (X : Type), Endorelation.WellFounded ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => by
    obtain ⟨m, _, g⟩ := h Bool (fun _ => True) ⟨∅, trivial⟩; exact g m trivial subset_rfl

theorem left_total : Endorelation.LeftTotal ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun a => ⟨a, by simp⟩

theorem right_total : Endorelation.RightTotal ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun a => ⟨a, by simp⟩

theorem left_unique :
    ¬ ∀ (X : Type), Endorelation.LeftUnique ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_unique :
    ¬ ∀ (X : Type), Endorelation.RightUnique ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem left_euclidean :
    ¬ ∀ (X : Type), Endorelation.LeftEuclidean ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem right_euclidean :
    ¬ ∀ (X : Type), Endorelation.RightEuclidean ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem difunctional :
    ¬ ∀ (X : Type), Endorelation.Difunctional ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem downward_directed :
    Endorelation.DownwardDirected ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun a b => ⟨a ∩ b, by simp⟩

theorem upward_directed : Endorelation.UpwardDirected ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun a b => ⟨a ∪ b, by simp⟩

theorem dense : Endorelation.Dense ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); grind

theorem complete : ¬ ∀ (X : Type), Endorelation.Complete ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem comparable :
    ¬ ∀ (X : Type), Endorelation.Comparable ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem incomparable :
    ¬ ∀ (X : Type), Endorelation.Incomparable ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem trichotomous :
    ¬ ∀ (X : Type), Endorelation.Trichotomous ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem compatible :
    ¬ ∀ (X : Type), Endorelation.Compatible ((· ⊆ ·) : Set X → Set X → Prop) := fun h =>
  absurd (h Bool 1 (fun x => (x 0)ᶜ) (fun _ => ∅) (fun _ => Set.univ) (by simp)) (by simp)

theorem set_like : Endorelation.SetLike ((· ⊆ ·) : Set X → Set X → Prop) :=
  by (repeat intro); tauto

theorem ferrers : ¬ ∀ (X : Type), Endorelation.Ferrers ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem semitransitive :
    ¬ ∀ (X : Type), Endorelation.Semitransitive ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => absurd (h Bool) (by subsets)

theorem has_increasing_pair :
    ¬ ∀ (X : Type), Endorelation.HasIncreasingPair ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => by
    obtain ⟨i, j, lt, s⟩ := h ℕ fun n => {n}
    exact lt.ne (Set.singleton_subset_singleton.mp s)

theorem has_least : Endorelation.HasLeast ((· ⊆ ·) : Set X → Set X → Prop) := ⟨∅, by simp⟩

theorem has_greatest : Endorelation.HasGreatest ((· ⊆ ·) : Set X → Set X → Prop) :=
  ⟨Set.univ, by simp⟩

theorem subsets_have_least :
    ¬ ∀ (X : Type), Endorelation.SubsetsHaveLeast ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => by
    obtain ⟨m, k | k, l⟩ := h Bool (fun s => s = of true false ∨ s = of false true) ⟨_, .inl rfl⟩
    · have := l _ (.inr rfl); simp [k, of_subset] at this
    · have := l _ (.inl rfl); simp [k, of_subset] at this

theorem locally_finite : ¬ ∀ (X : Type), Endorelation.LocallyFinite ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => Between.infinite (S := Set ℕ) ∅ Set.univ (fun n : ℕ => {n}) Set.singleton_injective (fun n =>
    ⟨Set.empty_subset _, Set.subset_univ _⟩) (h ℕ)

theorem dedekind_complete :
    ∀ (X : Type), Endorelation.DedekindComplete ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun _ => Complete.le

theorem rigid : ¬ ∀ (X : Type), Endorelation.Rigid ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => RelationMoves.parts.not_rigid (h Bool)

theorem has_joins : ∀ (X : Type), Endorelation.HasJoins ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun X a b => ⟨a ⊔ b, le_sup_left, le_sup_right, fun _ => sup_le⟩

theorem has_meets : ∀ (X : Type), Endorelation.HasMeets ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun X a b => ⟨a ⊓ b, inf_le_left, inf_le_right, fun _ => le_inf⟩

theorem many_to_many : ¬ ∀ (X : Type), Endorelation.ManyToMany ((· ⊆ ·) : Set X → Set X → Prop) :=
  fun h => (h Empty).1 fun a _ c _ _ => Subsingleton.elim a c

end endorelation.powerset.subset
