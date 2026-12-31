import Mathlib.Tactic.Tauto
import Odbas.Relations
import Odbas.Subsets

/-! (𝒫(X), =) -/

namespace endorelation.powerset.eq
open Odbas

theorem universal : ¬ ∀ (X : Type), Endorelation.Universal ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_universal (S := Set ℕ) (h ℕ)

theorem empty : ∀ (X : Type), ¬ Endorelation.Empty ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_empty

theorem identity : ∀ (X : Type), Endorelation.Identity ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.identity

theorem anti_identity :
    ∀ (X : Type), ¬ Endorelation.AntiIdentity ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_anti_identity

theorem reflexive : ∀ (X : Type), Endorelation.Reflexive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (X : Type), ¬ Endorelation.AntiReflexive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_anti_reflexive

theorem coreflexive : ∀ (X : Type), Endorelation.Coreflexive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (X : Type), ¬ Endorelation.AntiCoreflexive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (X : Type), Endorelation.LeftQuasiReflexive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (X : Type), Endorelation.RightQuasiReflexive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.right_quasi_reflexive

theorem symmetric : ∀ (X : Type), Endorelation.Symmetric ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.symmetric

theorem asymmetric : ∀ (X : Type), ¬ Endorelation.Asymmetric ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (X : Type), Endorelation.AntiSymmetric ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (X : Type), ¬ Endorelation.AntiAsymmetric ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_anti_asymmetric

theorem transitive : ∀ (X : Type), Endorelation.Transitive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (X : Type), ¬ Endorelation.AntiTransitive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ ∀ (X : Type), Endorelation.Cotransitive ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_cotransitive (S := Set ℕ) (h ℕ)

theorem quasi_transitive :
    ∀ (X : Type), Endorelation.QuasiTransitive ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ ∀ (X : Type), Endorelation.TransitivityOfIncomparability ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_transitivity_of_incomparability (S := Set ℕ) (h ℕ)

theorem well_founded : ∀ (X : Type), ¬ Endorelation.WellFounded ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_well_founded

theorem left_total : ∀ (X : Type), Endorelation.LeftTotal ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.left_total

theorem right_total : ∀ (X : Type), Endorelation.RightTotal ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.right_total

theorem left_unique : ∀ (X : Type), Endorelation.LeftUnique ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.left_unique

theorem right_unique : ∀ (X : Type), Endorelation.RightUnique ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (X : Type), Endorelation.LeftEuclidean ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (X : Type), Endorelation.RightEuclidean ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ ∀ (X : Type), Endorelation.DownwardDirected ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_downward_directed (S := Set ℕ) (h ℕ)

theorem upward_directed :
    ¬ ∀ (X : Type), Endorelation.UpwardDirected ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_upward_directed (S := Set ℕ) (h ℕ)

theorem difunctional : ∀ (X : Type), Endorelation.Difunctional ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.difunctional

theorem dense : ∀ (X : Type), Endorelation.Dense ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.dense

theorem complete : ¬ ∀ (X : Type), Endorelation.Complete ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_complete (S := Set ℕ) (h ℕ)

theorem comparable : ¬ ∀ (X : Type), Endorelation.Comparable ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_comparable (S := Set ℕ) (h ℕ)

theorem incomparable :
    ∀ (X : Type), ¬ Endorelation.Incomparable ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (X : Type), ¬ Endorelation.Trichotomous ((· = ·) : Set X → Set X → Prop) :=
  fun X => Relations.Eq.not_trichotomous

theorem ferrers : ¬ ∀ (X : Type), Endorelation.Ferrers ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_ferrers (S := Set ℕ) (h ℕ)

theorem semitransitive :
    ¬ ∀ (X : Type), Endorelation.Semitransitive ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_semitransitive (S := Set ℕ) (h ℕ)

theorem has_increasing_pair :
    ¬ ∀ (X : Type), Endorelation.HasIncreasingPair ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_has_increasing_pair (S := Set ℕ) (h ℕ)

theorem has_least : ¬ ∀ (X : Type), Endorelation.HasLeast ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_has_least (S := Set ℕ) (h ℕ)

theorem has_greatest : ¬ ∀ (X : Type), Endorelation.HasGreatest ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_has_greatest (S := Set ℕ) (h ℕ)

theorem subsets_have_least :
    ¬ ∀ (X : Type), Endorelation.SubsetsHaveLeast ((· = ·) : Set X → Set X → Prop) :=
  fun h => Relations.Eq.not_subsets_have_least (S := Set ℕ) (h ℕ)

theorem set_like : ∀ (X : Type), Endorelation.SetLike ((· = ·) : Set X → Set X → Prop) :=
  fun X => Endorelation.setLike _

end endorelation.powerset.eq
