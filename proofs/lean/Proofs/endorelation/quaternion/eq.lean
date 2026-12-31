import Odbas.Relations
import Odbas.Slices

/-! (ℍ, =) -/

namespace endorelation.quaternion.eq
open Odbas Odbas.Hypercomplex

private instance : Infinite (Quaternion ℝ) := .of_injective (fun r : ℝ => r • 1) fun _ _ h => real_injective h

theorem universal : ¬ Endorelation.Universal ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.left_total

theorem right_total : Endorelation.RightTotal ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.right_total

theorem left_unique : Endorelation.LeftUnique ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.left_unique

theorem right_unique : Endorelation.RightUnique ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional : Endorelation.Difunctional ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.dense

theorem complete : ¬ Endorelation.Complete ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_complete

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : Quaternion ℝ → Quaternion ℝ → Prop) :=
  Endorelation.setLike _

end endorelation.quaternion.eq
