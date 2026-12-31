import Odbas.Relations
import Odbas.Slices

/-! (𝕊, >) -/

namespace endorelation.sedenion.gt
open Odbas Odbas.Hypercomplex

private theorem o' : Relations.Lines (RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) := RealStep.lines (i := (up Octonion.i)) one_ne_zero fun r h => not_real (u := (up Octonion.i)) (by ext <;> simp [up, Octonion.i]) r h.symm
private theorem o : Relations.Lines (fun a b : Odbas.Sedenion => RealStep.lt b a) := o'.flip

theorem universal :
    ¬ Endorelation.Universal (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_universal o.toOpen

theorem empty :
    ¬ Endorelation.Empty (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_empty o.toOpen

theorem identity :
    ¬ Endorelation.Identity (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_identity o.toOpen

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_anti_identity o.toOpen

theorem reflexive :
    ¬ Endorelation.Reflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_reflexive o.toOpen

theorem anti_reflexive :
    Endorelation.AntiReflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_reflexive o.toOpen

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_coreflexive o.toOpen

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_coreflexive o.toOpen

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_left_quasi_reflexive o.toOpen

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_right_quasi_reflexive o.toOpen

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_symmetric o.toOpen

theorem asymmetric :
    Endorelation.Asymmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.asymmetric o.toOpen

theorem anti_symmetric :
    Endorelation.AntiSymmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_symmetric o.toOpen

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.anti_asymmetric o.toOpen

theorem transitive :
    Endorelation.Transitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.transitive o.toOpen

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_anti_transitive o.toOpen

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.quasi_transitive o.toOpen

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total :
    Endorelation.LeftTotal (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total :
    Endorelation.RightTotal (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_left_unique o.toOpen

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_right_unique o.toOpen

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_left_euclidean o.toOpen

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_right_euclidean o.toOpen

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_difunctional o.toOpen

theorem dense :
    Endorelation.Dense (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.dense o.toOpen

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_comparable o.toOpen

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_incomparable o.toOpen

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_has_increasing_pair o.toOpen

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_has_least o.toOpen

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_has_greatest o.toOpen

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.not_subsets_have_least o.toOpen

theorem cotransitive :
    ¬ Endorelation.Cotransitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_cotransitive o

theorem complete :
    ¬ Endorelation.Complete (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_complete o

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_transitivity_of_incomparability o

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_trichotomous o

theorem ferrers :
    ¬ Endorelation.Ferrers (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_ferrers o

theorem semitransitive :
    ¬ Endorelation.Semitransitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_semitransitive o

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_upward_directed o

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.not_downward_directed o

theorem set_like :
    Endorelation.SetLike (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Endorelation.setLike _

end endorelation.sedenion.gt
