import Odbas.Partitions
import Odbas.Relations
import Odbas.Sizes

/-! (Part(X), =) -/

namespace endorelation.partition.eq
open Odbas

theorem universal :
    ¬ ∀ (X : Type), Endorelation.Universal ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_universal (S := Setoid ℕ) (h ℕ)

theorem empty : ∀ (X : Type), ¬ Endorelation.Empty ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_empty

theorem identity : ∀ (X : Type), Endorelation.Identity ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.identity

theorem anti_identity :
    ∀ (X : Type), ¬ Endorelation.AntiIdentity ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_anti_identity

theorem reflexive : ∀ (X : Type), Endorelation.Reflexive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.reflexive

theorem anti_reflexive :
    ∀ (X : Type), ¬ Endorelation.AntiReflexive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_anti_reflexive

theorem coreflexive :
    ∀ (X : Type), Endorelation.Coreflexive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.coreflexive

theorem anti_coreflexive :
    ∀ (X : Type), ¬ Endorelation.AntiCoreflexive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    ∀ (X : Type), Endorelation.LeftQuasiReflexive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    ∀ (X : Type), Endorelation.RightQuasiReflexive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.right_quasi_reflexive

theorem symmetric : ∀ (X : Type), Endorelation.Symmetric ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.symmetric

theorem asymmetric :
    ∀ (X : Type), ¬ Endorelation.Asymmetric ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_asymmetric

theorem anti_symmetric :
    ∀ (X : Type), Endorelation.AntiSymmetric ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ∀ (X : Type), ¬ Endorelation.AntiAsymmetric ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_anti_asymmetric

theorem transitive :
    ∀ (X : Type), Endorelation.Transitive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.transitive

theorem anti_transitive :
    ∀ (X : Type), ¬ Endorelation.AntiTransitive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ ∀ (X : Type), Endorelation.Cotransitive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_cotransitive (S := Setoid ℕ) (h ℕ)

theorem quasi_transitive :
    ∀ (X : Type), Endorelation.QuasiTransitive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ ∀ (X : Type), Endorelation.TransitivityOfIncomparability ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_transitivity_of_incomparability (S := Setoid ℕ) (h ℕ)

theorem well_founded :
    ∀ (X : Type), ¬ Endorelation.WellFounded ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_well_founded

theorem left_total : ∀ (X : Type), Endorelation.LeftTotal ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.left_total

theorem right_total :
    ∀ (X : Type), Endorelation.RightTotal ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.right_total

theorem left_unique :
    ∀ (X : Type), Endorelation.LeftUnique ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.left_unique

theorem right_unique :
    ∀ (X : Type), Endorelation.RightUnique ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.right_unique

theorem left_euclidean :
    ∀ (X : Type), Endorelation.LeftEuclidean ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.left_euclidean

theorem right_euclidean :
    ∀ (X : Type), Endorelation.RightEuclidean ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ ∀ (X : Type), Endorelation.DownwardDirected ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_downward_directed (S := Setoid ℕ) (h ℕ)

theorem upward_directed :
    ¬ ∀ (X : Type), Endorelation.UpwardDirected ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_upward_directed (S := Setoid ℕ) (h ℕ)

theorem difunctional :
    ∀ (X : Type), Endorelation.Difunctional ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.difunctional

theorem dense : ∀ (X : Type), Endorelation.Dense ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.dense

theorem complete : ¬ ∀ (X : Type), Endorelation.Complete ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_complete (S := Setoid ℕ) (h ℕ)

theorem comparable :
    ¬ ∀ (X : Type), Endorelation.Comparable ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_comparable (S := Setoid ℕ) (h ℕ)

theorem incomparable :
    ∀ (X : Type), ¬ Endorelation.Incomparable ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_incomparable

theorem trichotomous :
    ∀ (X : Type), ¬ Endorelation.Trichotomous ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Relations.Eq.not_trichotomous

theorem ferrers : ¬ ∀ (X : Type), Endorelation.Ferrers ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_ferrers (S := Setoid ℕ) (h ℕ)

theorem semitransitive :
    ¬ ∀ (X : Type), Endorelation.Semitransitive ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_semitransitive (S := Setoid ℕ) (h ℕ)

theorem has_increasing_pair :
    ¬ ∀ (X : Type), Endorelation.HasIncreasingPair ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_has_increasing_pair (S := Setoid ℕ) (h ℕ)

theorem has_least : ¬ ∀ (X : Type), Endorelation.HasLeast ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_has_least (S := Setoid ℕ) (h ℕ)

theorem has_greatest :
    ¬ ∀ (X : Type), Endorelation.HasGreatest ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_has_greatest (S := Setoid ℕ) (h ℕ)

theorem subsets_have_least :
    ¬ ∀ (X : Type), Endorelation.SubsetsHaveLeast ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun h => Relations.Eq.not_subsets_have_least (S := Setoid ℕ) (h ℕ)

theorem set_like : ∀ (X : Type), Endorelation.SetLike ((· = ·) : Setoid X → Setoid X → Prop) :=
  fun X => Endorelation.setLike _

end endorelation.partition.eq
