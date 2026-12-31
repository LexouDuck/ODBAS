import Odbas.Relations
import Odbas.Slices

/-! (𝕆, =) -/

namespace endorelation.octonion.eq
open Odbas Odbas.Hypercomplex

private instance : Infinite (Odbas.Octonion) := .of_injective (fun r : ℝ => r • 1) fun _ _ h => real_injective h

theorem universal : ¬ Endorelation.Universal ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.left_total

theorem right_total : Endorelation.RightTotal ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.right_total

theorem left_unique : Endorelation.LeftUnique ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.dense

theorem complete : ¬ Endorelation.Complete ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : Odbas.Octonion → Odbas.Octonion → Prop) :=
  Endorelation.setLike _

end endorelation.octonion.eq
