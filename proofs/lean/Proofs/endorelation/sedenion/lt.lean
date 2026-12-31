import Odbas.Relations
import Odbas.Slices

/-! (𝕊, <) -/

namespace endorelation.sedenion.lt
open Odbas Odbas.Hypercomplex

private theorem o : Relations.Lines (RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) := RealStep.lines (i := (up Octonion.i)) one_ne_zero fun r h => not_real (u := (up Octonion.i)) (by ext <;> simp [up, Octonion.i]) r h.symm

theorem universal :
    ¬ Endorelation.Universal (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_universal o.toOpen

theorem empty :
    ¬ Endorelation.Empty (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_empty o.toOpen

theorem identity :
    ¬ Endorelation.Identity (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_identity o.toOpen

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_anti_identity o.toOpen

theorem reflexive :
    ¬ Endorelation.Reflexive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_reflexive o.toOpen

theorem anti_reflexive :
    Endorelation.AntiReflexive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_reflexive o.toOpen

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_coreflexive o.toOpen

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_coreflexive o.toOpen

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_left_quasi_reflexive o.toOpen

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_right_quasi_reflexive o.toOpen

theorem symmetric :
    ¬ Endorelation.Symmetric (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_symmetric o.toOpen

theorem asymmetric :
    Endorelation.Asymmetric (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.asymmetric o.toOpen

theorem anti_symmetric :
    Endorelation.AntiSymmetric (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_symmetric o.toOpen

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_asymmetric o.toOpen

theorem transitive :
    Endorelation.Transitive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.transitive o.toOpen

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_anti_transitive o.toOpen

theorem quasi_transitive :
    Endorelation.QuasiTransitive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.quasi_transitive o.toOpen

theorem well_founded :
    ¬ Endorelation.WellFounded (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total :
    Endorelation.LeftTotal (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total :
    Endorelation.RightTotal (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_left_unique o.toOpen

theorem right_unique :
    ¬ Endorelation.RightUnique (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_right_unique o.toOpen

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_left_euclidean o.toOpen

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_right_euclidean o.toOpen

theorem difunctional :
    ¬ Endorelation.Difunctional (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_difunctional o.toOpen

theorem dense : Endorelation.Dense (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.dense o.toOpen

theorem comparable :
    ¬ Endorelation.Comparable (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_comparable o.toOpen

theorem incomparable :
    ¬ Endorelation.Incomparable (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_incomparable o.toOpen

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_has_increasing_pair o.toOpen

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_has_least o.toOpen

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_has_greatest o.toOpen

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_subsets_have_least o.toOpen

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_cotransitive o

theorem complete :
    ¬ Endorelation.Complete (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_complete o

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_transitivity_of_incomparability o

theorem trichotomous :
    ¬ Endorelation.Trichotomous (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_trichotomous o

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_ferrers o

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_semitransitive o

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_upward_directed o

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_downward_directed o

theorem set_like :
    Endorelation.SetLike (Odbas.RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Endorelation.setLike _

end endorelation.sedenion.lt
