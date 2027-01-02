import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℝ*, ≠) -/

namespace endorelation.real_nonzero.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Relations.Ne.not_identity

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Relations.Ne.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed : Endorelation.DownwardDirected ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Relations.Ne.complete

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Relations.Ne.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : ℝˣ → ℝˣ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : ℝˣ → ℝˣ → Prop) :=
  Between.ne

end endorelation.real_nonzero.ne
