import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Heisenberg
import Odbas.Relations
import Odbas.Sizes

/-! (H₃(ℝ), ≠) -/

namespace endorelation.heisenberg.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_empty

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.left_total

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.complete

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Between.ne

end endorelation.heisenberg.ne
