import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℝ, ≠) -/

namespace endorelation.real.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.not_identity

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed : Endorelation.DownwardDirected ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.complete

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : ℝ → ℝ → Prop) := Relations.Ne.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : ℝ → ℝ → Prop) :=
  Between.ne

end endorelation.real.ne
