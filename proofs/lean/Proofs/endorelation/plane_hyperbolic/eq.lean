import Mathlib.Tactic.NormNum
import Odbas.LineFacts
import Odbas.Relations
import Odbas.Sizes

/-! (ℒ(H²), =) -/

namespace endorelation.plane_hyperbolic.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_universal

theorem empty :
    ¬ Endorelation.Empty ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_empty

theorem identity :
    Endorelation.Identity ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive :
    Endorelation.Transitive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.left_total

theorem right_total :
    Endorelation.RightTotal ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.right_total

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.difunctional

theorem dense :
    Endorelation.Dense ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.dense

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers :
    ¬ Endorelation.Ferrers ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like :
    Endorelation.SetLike ((· = ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Endorelation.setLike _

end endorelation.plane_hyperbolic.eq
