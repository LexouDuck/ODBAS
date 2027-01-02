import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.Defs
import Odbas.Between
import Odbas.Groups
import Odbas.Relations
import Odbas.Sizes

/-! (𝕊¹, ≠) -/

namespace endorelation.circle.ne
open Odbas

theorem universal :
    ¬ Endorelation.Universal ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_universal

theorem empty :
    ¬ Endorelation.Empty ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_empty

theorem identity :
    ¬ Endorelation.Identity ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_identity

theorem anti_identity :
    Endorelation.AntiIdentity ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive :
    ¬ Endorelation.Reflexive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive :
    Endorelation.AntiReflexive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive :
    ¬ Endorelation.Coreflexive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric :
    Endorelation.Symmetric ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.symmetric

theorem asymmetric :
    ¬ Endorelation.Asymmetric ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric :
    ¬ Endorelation.AntiSymmetric ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive :
    ¬ Endorelation.Transitive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive :
    Endorelation.Cotransitive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive :
    Endorelation.QuasiTransitive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded :
    ¬ Endorelation.WellFounded ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total :
    Endorelation.LeftTotal ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.left_total

theorem right_total :
    Endorelation.RightTotal ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.right_total

theorem left_unique :
    ¬ Endorelation.LeftUnique ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique :
    ¬ Endorelation.RightUnique ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed :
    Endorelation.DownwardDirected ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed :
    Endorelation.UpwardDirected ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional :
    ¬ Endorelation.Difunctional ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_difunctional

theorem dense :
    Endorelation.Dense ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.dense

theorem complete :
    Endorelation.Complete ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.complete

theorem comparable :
    ¬ Endorelation.Comparable ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable :
    ¬ Endorelation.Incomparable ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous :
    ¬ Endorelation.Trichotomous ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers :
    ¬ Endorelation.Ferrers ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_ferrers

theorem semitransitive :
    ¬ Endorelation.Semitransitive ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least :
    ¬ Endorelation.HasLeast ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest :
    ¬ Endorelation.HasGreatest ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like :
    Endorelation.SetLike ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite ((· ≠ ·) : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → Prop) :=
  Between.ne

end endorelation.circle.ne
