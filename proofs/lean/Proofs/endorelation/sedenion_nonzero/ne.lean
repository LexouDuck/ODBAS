import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Octonions
import Odbas.Relations
import Odbas.Sizes

/-! (𝕊*, ≠) -/

namespace endorelation.sedenion_nonzero.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_universal

theorem empty :
    ¬ Endorelation.Empty ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_empty

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.left_total

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_difunctional

theorem dense :
    Endorelation.Dense ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.dense

theorem complete :
    Endorelation.Complete ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.complete

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like :
    Endorelation.SetLike ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Between.ne

end endorelation.sedenion_nonzero.ne
