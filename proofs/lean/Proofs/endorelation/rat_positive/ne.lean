import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℚ⁺*, ≠) -/

namespace endorelation.rat_positive.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_empty

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.left_total

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.complete

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Between.ne

end endorelation.rat_positive.ne
