import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Basic
import Odbas.Relations

/-! (ℝ, =) -/

namespace endorelation.real.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.identity

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.reflexive

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric : Endorelation.AntiSymmetric ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive : ¬ Endorelation.Cotransitive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.left_total

theorem right_total : Endorelation.RightTotal ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.right_total

theorem left_unique : Endorelation.LeftUnique ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.left_unique

theorem right_unique : Endorelation.RightUnique ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean : Endorelation.LeftEuclidean ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean : Endorelation.RightEuclidean ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed : ¬ Endorelation.DownwardDirected ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed : ¬ Endorelation.UpwardDirected ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional : Endorelation.Difunctional ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.dense

theorem complete : ¬ Endorelation.Complete ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.not_complete

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : ℝ → ℝ → Prop) := Relations.Eq.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· = ·) : ℝ → ℝ → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : ℝ → ℝ → Prop) := Endorelation.setLike _

end endorelation.real.eq
