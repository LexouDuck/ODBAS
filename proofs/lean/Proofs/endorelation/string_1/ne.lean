import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (Σ₁*, ≠) -/

namespace endorelation.string_1.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.complete

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : List (Fin 1) → List (Fin 1) → Prop) :=
  Between.ne

end endorelation.string_1.ne
