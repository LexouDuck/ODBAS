import Odbas.Relations

/-! (Σ₂*, =) -/

namespace endorelation.string_2.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.left_total

theorem right_total : Endorelation.RightTotal ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.right_total

theorem left_unique : Endorelation.LeftUnique ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.left_unique

theorem right_unique : Endorelation.RightUnique ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional : Endorelation.Difunctional ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.dense

theorem complete : ¬ Endorelation.Complete ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_complete

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : List (Fin 2) → List (Fin 2) → Prop) :=
  Endorelation.setLike _

end endorelation.string_2.eq
