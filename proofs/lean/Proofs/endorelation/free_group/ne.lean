import Mathlib.GroupTheory.FreeGroup.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (F₂, ≠) -/

namespace endorelation.free_group.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.complete

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : FreeGroup Bool → FreeGroup Bool → Prop) :=
  Between.ne

end endorelation.free_group.ne
