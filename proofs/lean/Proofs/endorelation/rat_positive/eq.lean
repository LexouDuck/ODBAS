import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Odbas.Relations
import Odbas.Sizes

/-! (ℚ⁺*, =) -/

namespace endorelation.rat_positive.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive :
    Endorelation.Transitive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.left_total

theorem right_total :
    Endorelation.RightTotal ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.right_total

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.dense

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : {x : ℚ // 0 < x} → {x : ℚ // 0 < x} → Prop) :=
  Endorelation.setLike _

end endorelation.rat_positive.eq
