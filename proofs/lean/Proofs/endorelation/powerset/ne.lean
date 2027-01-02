import Mathlib.Tactic.Tauto
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes
import Odbas.Subsets

/-! (𝒫(X), ≠) -/

namespace endorelation.powerset.ne
open Odbas

private theorem pair : (∅ : Set Unit) ≠ Set.univ := fun h => (h ▸ trivial : () ∈ (∅ : Set Unit))
private theorem two : ∀ x : Set Unit, x = (∅ : Set Unit) ∨ x = Set.univ := fun x => by
  by_cases h : () ∈ x
  · exact .inr (Set.eq_univ_of_forall fun _ => h)
  · exact .inl (Set.eq_empty_of_forall_notMem fun _ => h)

theorem universal : ∀ (X : Type), ¬ Endorelation.Universal ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_universal

theorem empty : ¬ ∀ (X : Type), Endorelation.Empty ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_empty (S := Set ℕ) (h ℕ)

theorem identity : ∀ (X : Type), ¬ Endorelation.Identity ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_identity

theorem anti_identity : ∀ (X : Type), Endorelation.AntiIdentity ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.anti_identity

theorem reflexive : ∀ (X : Type), ¬ Endorelation.Reflexive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_reflexive

theorem anti_reflexive :
    ∀ (X : Type), Endorelation.AntiReflexive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.anti_reflexive

theorem coreflexive : ¬ ∀ (X : Type), Endorelation.Coreflexive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_coreflexive (S := Set ℕ) (h ℕ)

theorem anti_coreflexive :
    ∀ (X : Type), Endorelation.AntiCoreflexive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ ∀ (X : Type), Endorelation.LeftQuasiReflexive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_left_quasi_reflexive (S := Set ℕ) (h ℕ)

theorem right_quasi_reflexive :
    ¬ ∀ (X : Type), Endorelation.RightQuasiReflexive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_right_quasi_reflexive (S := Set ℕ) (h ℕ)

theorem symmetric : ∀ (X : Type), Endorelation.Symmetric ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.symmetric

theorem asymmetric : ¬ ∀ (X : Type), Endorelation.Asymmetric ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_asymmetric (S := Set ℕ) (h ℕ)

theorem anti_symmetric :
    ¬ ∀ (X : Type), Endorelation.AntiSymmetric ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_anti_symmetric (S := Set ℕ) (h ℕ)

theorem anti_asymmetric :
    ∀ (X : Type), Endorelation.AntiAsymmetric ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.anti_asymmetric

theorem transitive : ¬ ∀ (X : Type), Endorelation.Transitive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_transitive (S := Set ℕ) (h ℕ)

theorem anti_transitive :
    ¬ ∀ (X : Type), Endorelation.AntiTransitive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_anti_transitive (S := Set ℕ) (h ℕ)

theorem cotransitive : ∀ (X : Type), Endorelation.Cotransitive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.cotransitive

theorem quasi_transitive :
    ∀ (X : Type), Endorelation.QuasiTransitive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    ∀ (X : Type), Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ ∀ (X : Type), Endorelation.WellFounded ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_well_founded (S := Set ℕ) (h ℕ)

theorem left_total : ¬ ∀ (X : Type), Endorelation.LeftTotal ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_left_total_of_one (S := Set Empty) (h Empty)

theorem right_total : ¬ ∀ (X : Type), Endorelation.RightTotal ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_right_total_of_one (S := Set Empty) (h Empty)

theorem left_unique : ¬ ∀ (X : Type), Endorelation.LeftUnique ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_left_unique (S := Set ℕ) (h ℕ)

theorem right_unique : ¬ ∀ (X : Type), Endorelation.RightUnique ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_right_unique (S := Set ℕ) (h ℕ)

theorem left_euclidean :
    ¬ ∀ (X : Type), Endorelation.LeftEuclidean ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_left_euclidean (S := Set ℕ) (h ℕ)

theorem right_euclidean :
    ¬ ∀ (X : Type), Endorelation.RightEuclidean ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_right_euclidean (S := Set ℕ) (h ℕ)

theorem downward_directed :
    ¬ ∀ (X : Type), Endorelation.DownwardDirected ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_downward_directed_of_two pair two (h Unit)

theorem upward_directed :
    ¬ ∀ (X : Type), Endorelation.UpwardDirected ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_upward_directed_of_two pair two (h Unit)

theorem difunctional :
    ¬ ∀ (X : Type), Endorelation.Difunctional ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_difunctional (S := Set ℕ) (h ℕ)

theorem dense : ¬ ∀ (X : Type), Endorelation.Dense ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_dense_of_two pair two (h Unit)

theorem complete : ∀ (X : Type), Endorelation.Complete ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.complete

theorem comparable : ∀ (X : Type), ¬ Endorelation.Comparable ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_comparable

theorem incomparable :
    ¬ ∀ (X : Type), Endorelation.Incomparable ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_incomparable (S := Set ℕ) (h ℕ)

theorem trichotomous :
    ¬ ∀ (X : Type), Endorelation.Trichotomous ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_trichotomous (S := Set ℕ) (h ℕ)

theorem ferrers : ¬ ∀ (X : Type), Endorelation.Ferrers ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_ferrers (S := Set ℕ) (h ℕ)

theorem semitransitive :
    ¬ ∀ (X : Type), Endorelation.Semitransitive ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_semitransitive (S := Set ℕ) (h ℕ)

theorem has_increasing_pair :
    ∀ (X : Type), ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_has_increasing_pair

theorem has_least : ∀ (X : Type), ¬ Endorelation.HasLeast ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_has_least

theorem has_greatest : ∀ (X : Type), ¬ Endorelation.HasGreatest ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ∀ (X : Type), ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Relations.Ne.not_subsets_have_least

theorem set_like : ∀ (X : Type), Endorelation.SetLike ((· ≠ ·) : Set X → Set X → Prop) :=
  fun X => Endorelation.setLike _

theorem many_to_many : ¬ ∀ (X : Type), Endorelation.ManyToMany ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Relations.Ne.not_many_to_many_of_one (S := Set Empty) (h Empty)

theorem locally_finite : ¬ ∀ (X : Type), Endorelation.LocallyFinite ((· ≠ ·) : Set X → Set X → Prop) :=
  fun h => Between.ne (S := Set ℕ) (h ℕ)

end endorelation.powerset.ne
