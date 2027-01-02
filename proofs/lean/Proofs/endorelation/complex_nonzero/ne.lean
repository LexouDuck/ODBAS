import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℂ*, ≠) -/

namespace endorelation.complex_nonzero.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Relations.Ne.not_identity

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Relations.Ne.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed : Endorelation.DownwardDirected ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Relations.Ne.complete

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Relations.Ne.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : ℂˣ → ℂˣ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : ℂˣ → ℂˣ → Prop) :=
  Between.ne

end endorelation.complex_nonzero.ne
