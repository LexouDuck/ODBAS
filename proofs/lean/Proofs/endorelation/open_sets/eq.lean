import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens
import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.OpenSets

/-! (𝒪(ℝ), =) -/

namespace endorelation.open_sets.eq
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_universal

theorem empty :
    ¬ Endorelation.Empty ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_empty

theorem identity :
    Endorelation.Identity ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.identity

theorem anti_identity :
    ¬ Endorelation.AntiIdentity ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive :
    Endorelation.Reflexive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.reflexive

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive :
    Endorelation.Coreflexive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric :
    Endorelation.AntiSymmetric ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive :
    Endorelation.Transitive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive :
    ¬ Endorelation.Cotransitive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.left_total

theorem right_total :
    Endorelation.RightTotal ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.right_total

theorem left_unique :
    Endorelation.LeftUnique ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.left_unique

theorem right_unique :
    Endorelation.RightUnique ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean :
    Endorelation.LeftEuclidean ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean :
    Endorelation.RightEuclidean ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.right_euclidean

theorem difunctional :
    Endorelation.Difunctional ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.difunctional

theorem downward_directed :
    ¬ Endorelation.DownwardDirected ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed :
    ¬ Endorelation.UpwardDirected ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_upward_directed

theorem dense :
    Endorelation.Dense ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.dense

theorem complete :
    ¬ Endorelation.Complete ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_complete

theorem comparable :
    ¬ Endorelation.Comparable ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_trichotomous

theorem set_like :
    Endorelation.SetLike ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Endorelation.setLike _

theorem ferrers :
    ¬ Endorelation.Ferrers ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  have : Infinite OpenSets.Open := Infinite.of_injective OpenSets.single fun _ _ h => OpenSets.single_le.mp h.le; Relations.Eq.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· = ·) : TopologicalSpace.Opens ℝ → TopologicalSpace.Opens ℝ → Prop) :=
  Relations.Eq.not_subsets_have_least

end endorelation.open_sets.eq
