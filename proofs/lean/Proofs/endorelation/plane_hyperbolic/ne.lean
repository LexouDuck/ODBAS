import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.LineFacts
import Odbas.Relations
import Odbas.Sizes

/-! (ℒ(H²), ≠) -/

namespace endorelation.plane_hyperbolic.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_universal

theorem empty :
    ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_empty

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.left_total

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_difunctional

theorem dense :
    Endorelation.Dense ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.dense

theorem complete :
    Endorelation.Complete ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.complete

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like :
    Endorelation.SetLike ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Undirected (-1) → Odbas.Undirected (-1) → Prop) :=
  Between.ne

end endorelation.plane_hyperbolic.ne
