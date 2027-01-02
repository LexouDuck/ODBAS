import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Complex.Module
import Odbas.Between
import Odbas.Relations
import Odbas.Sizes

/-! (ℂ, ≠) -/

namespace endorelation.complex.ne
open Odbas

theorem universal : ¬ Endorelation.Universal ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_universal

theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.not_empty

theorem identity : ¬ Endorelation.Identity ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.not_identity

theorem anti_identity : Endorelation.AntiIdentity ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.anti_identity

theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_reflexive

theorem anti_reflexive : Endorelation.AntiReflexive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.anti_reflexive

theorem coreflexive : ¬ Endorelation.Coreflexive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_coreflexive

theorem anti_coreflexive : Endorelation.AntiCoreflexive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.anti_coreflexive

theorem left_quasi_reflexive : ¬ Endorelation.LeftQuasiReflexive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_left_quasi_reflexive

theorem right_quasi_reflexive : ¬ Endorelation.RightQuasiReflexive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_asymmetric

theorem anti_symmetric : ¬ Endorelation.AntiSymmetric ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_anti_symmetric

theorem anti_asymmetric : Endorelation.AntiAsymmetric ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.anti_asymmetric

theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_anti_transitive

theorem cotransitive : Endorelation.Cotransitive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.quasi_transitive

theorem transitivity_of_incomparability :
    Endorelation.TransitivityOfIncomparability ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.left_total

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.right_total

theorem left_unique : ¬ Endorelation.LeftUnique ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_left_unique

theorem right_unique : ¬ Endorelation.RightUnique ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_right_unique

theorem left_euclidean : ¬ Endorelation.LeftEuclidean ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_left_euclidean

theorem right_euclidean : ¬ Endorelation.RightEuclidean ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_right_euclidean

theorem downward_directed : Endorelation.DownwardDirected ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.downward_directed

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.upward_directed

theorem difunctional : ¬ Endorelation.Difunctional ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_difunctional

theorem dense : Endorelation.Dense ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.dense

theorem complete : Endorelation.Complete ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.complete

theorem comparable : ¬ Endorelation.Comparable ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· ≠ ·) : ℂ → ℂ → Prop) := Relations.Ne.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Relations.Ne.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· ≠ ·) : ℂ → ℂ → Prop) := Endorelation.setLike _

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : ℂ → ℂ → Prop) :=
  Between.ne

end endorelation.complex.ne
