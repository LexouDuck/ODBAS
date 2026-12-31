import Mathlib.GroupTheory.FreeGroup.Basic
import Odbas.Relations
import Odbas.Sizes

/-! (F₂, =) -/

namespace endorelation.free_group.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.left_total

theorem right_total : Endorelation.RightTotal ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.right_total

theorem left_unique : Endorelation.LeftUnique ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.dense

theorem complete : ¬ Endorelation.Complete ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Endorelation.setLike _

end endorelation.free_group.eq
