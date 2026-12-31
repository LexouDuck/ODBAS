import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas.Relations
import Odbas.Sizes

/-! (ℂ*, =) -/

namespace endorelation.complex_nonzero.eq
open Odbas

theorem universal : ¬ Endorelation.Universal ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_universal

theorem empty : ¬ Endorelation.Empty ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.not_empty

theorem identity : Endorelation.Identity ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.identity

theorem anti_identity : ¬ Endorelation.AntiIdentity ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_anti_identity

theorem reflexive : Endorelation.Reflexive ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.reflexive

theorem anti_reflexive : ¬ Endorelation.AntiReflexive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_anti_reflexive

theorem coreflexive : Endorelation.Coreflexive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.coreflexive

theorem anti_coreflexive : ¬ Endorelation.AntiCoreflexive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_anti_coreflexive

theorem left_quasi_reflexive : Endorelation.LeftQuasiReflexive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.left_quasi_reflexive

theorem right_quasi_reflexive : Endorelation.RightQuasiReflexive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.right_quasi_reflexive

theorem symmetric : Endorelation.Symmetric ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.symmetric

theorem asymmetric : ¬ Endorelation.Asymmetric ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_asymmetric

theorem anti_symmetric : Endorelation.AntiSymmetric ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.anti_symmetric

theorem anti_asymmetric : ¬ Endorelation.AntiAsymmetric ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_anti_asymmetric

theorem transitive : Endorelation.Transitive ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.transitive

theorem anti_transitive : ¬ Endorelation.AntiTransitive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_anti_transitive

theorem cotransitive : ¬ Endorelation.Cotransitive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_cotransitive

theorem quasi_transitive : Endorelation.QuasiTransitive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.quasi_transitive

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_transitivity_of_incomparability

theorem well_founded : ¬ Endorelation.WellFounded ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_well_founded

theorem left_total : Endorelation.LeftTotal ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.left_total

theorem right_total : Endorelation.RightTotal ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.right_total

theorem left_unique : Endorelation.LeftUnique ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.left_unique

theorem right_unique : Endorelation.RightUnique ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.right_unique

theorem left_euclidean : Endorelation.LeftEuclidean ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.left_euclidean

theorem right_euclidean : Endorelation.RightEuclidean ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.right_euclidean

theorem downward_directed : ¬ Endorelation.DownwardDirected ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_downward_directed

theorem upward_directed : ¬ Endorelation.UpwardDirected ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_upward_directed

theorem difunctional : Endorelation.Difunctional ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.difunctional

theorem dense : Endorelation.Dense ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.dense

theorem complete : ¬ Endorelation.Complete ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.not_complete

theorem comparable : ¬ Endorelation.Comparable ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_comparable

theorem incomparable : ¬ Endorelation.Incomparable ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_incomparable

theorem trichotomous : ¬ Endorelation.Trichotomous ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_trichotomous

theorem ferrers : ¬ Endorelation.Ferrers ((· = ·) : ℂˣ → ℂˣ → Prop) := Relations.Eq.not_ferrers

theorem semitransitive : ¬ Endorelation.Semitransitive ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_semitransitive

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_has_increasing_pair

theorem has_least : ¬ Endorelation.HasLeast ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_has_least

theorem has_greatest : ¬ Endorelation.HasGreatest ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_has_greatest

theorem subsets_have_least : ¬ Endorelation.SubsetsHaveLeast ((· = ·) : ℂˣ → ℂˣ → Prop) :=
  Relations.Eq.not_subsets_have_least

theorem set_like : Endorelation.SetLike ((· = ·) : ℂˣ → ℂˣ → Prop) := Endorelation.setLike _

end endorelation.complex_nonzero.eq
