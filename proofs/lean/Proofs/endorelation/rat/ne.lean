import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℚ, ≠) -/

namespace endorelation.rat.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.not_identity

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed : Endorelation.DownwardDirected ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.complete

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : ℚ → ℚ → Prop) := Relations.Ne.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : ℚ → ℚ → Prop) :=
  Between.ne

end endorelation.rat.ne
