import Mathlib.Tactic.NormNum
import Odbas.Heisenberg
import Odbas.Relations
import Odbas.Sizes

/-! (H₃(ℝ), =) -/

namespace endorelation.heisenberg.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive :
    Endorelation.Transitive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.left_total

theorem right_total :
    Endorelation.RightTotal ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.right_total

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.dense

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : Odbas.Heisenberg → Odbas.Heisenberg → Prop) :=
  Endorelation.setLike _

end endorelation.heisenberg.eq
