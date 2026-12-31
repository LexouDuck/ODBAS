import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Odbas.Relations

/-! (ℚ, =) -/

namespace endorelation.rat.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.identity

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.reflexive

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric : Endorelation.AntiSymmetric ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive : ¬ Endorelation.Cotransitive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.left_total

theorem right_total : Endorelation.RightTotal ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.right_total

theorem left_unique : Endorelation.LeftUnique ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.left_unique

theorem right_unique : Endorelation.RightUnique ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean : Endorelation.LeftEuclidean ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean : Endorelation.RightEuclidean ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed : ¬ Endorelation.DownwardDirected ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed : ¬ Endorelation.UpwardDirected ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional : Endorelation.Difunctional ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.dense

theorem complete : ¬ Endorelation.Complete ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.not_complete

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : ℚ → ℚ → Prop) := Relations.Eq.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· = ·) : ℚ → ℚ → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : ℚ → ℚ → Prop) := Endorelation.setLike _

end endorelation.rat.eq
