import Odbas.Relations
import Odbas.Slices

/-! (𝕊, ≥) -/

namespace endorelation.sedenion.ge
open Odbas Odbas.Hypercomplex

private theorem o' : Relations.Lines (RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) := RealStep.lines (i := (up Octonion.i)) one_ne_zero fun r h => not_real (u := (up Octonion.i)) (by ext <;> simp [up, Octonion.i]) r h.symm
private theorem o : Relations.Lines (fun a b : Odbas.Sedenion => RealStep.lt b a) := o'.flip
private theorem le (a b : Odbas.Sedenion) : RealStep.le b a ↔ RealStep.lt b a ∨ a = b := (RealStep.le_iff b a).trans (or_congr Iff.rfl eq_comm)

theorem universal :
    ¬ Endorelation.Universal (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_universal le o.toOpen

theorem empty :
    ¬ Endorelation.Empty (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_empty le o.toOpen

theorem identity :
    ¬ Endorelation.Identity (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_identity le o.toOpen

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_identity le o.toOpen

theorem reflexive :
    Endorelation.Reflexive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.reflexive le o.toOpen

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_reflexive le o.toOpen

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_coreflexive le o.toOpen

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_coreflexive le o.toOpen

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.left_quasi_reflexive le o.toOpen

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.right_quasi_reflexive le o.toOpen

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_symmetric le o.toOpen

theorem asymmetric :
    ¬ Endorelation.Asymmetric (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_asymmetric le o.toOpen

theorem anti_symmetric :
    Endorelation.AntiSymmetric (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.anti_symmetric le o.toOpen

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_asymmetric le o.toOpen

theorem transitive :
    Endorelation.Transitive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.transitive le o.toOpen

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_transitive le o.toOpen

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.quasi_transitive le o.toOpen

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_well_founded le o.toOpen

theorem left_total :
    Endorelation.LeftTotal (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.left_total le o.toOpen

theorem right_total :
    Endorelation.RightTotal (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.right_total le o.toOpen

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_left_unique le o.toOpen

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_right_unique le o.toOpen

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_left_euclidean le o.toOpen

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_right_euclidean le o.toOpen

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_difunctional le o.toOpen

theorem dense :
    Endorelation.Dense (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.dense le o.toOpen

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_incomparable le o.toOpen

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_trichotomous le o.toOpen

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_has_increasing_pair le o.toOpen

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_has_least le o.toOpen

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_has_greatest le o.toOpen

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_subsets_have_least le o.toOpen

theorem cotransitive :
    ¬ Endorelation.Cotransitive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_cotransitive le o

theorem complete :
    ¬ Endorelation.Complete (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_complete le o

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_comparable le o

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_transitivity_of_incomparability le o

theorem ferrers :
    ¬ Endorelation.Ferrers (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_ferrers le o

theorem semitransitive :
    ¬ Endorelation.Semitransitive (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_semitransitive le o

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_upward_directed le o

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_downward_directed le o

theorem set_like :
    Endorelation.SetLike (fun a b => Odbas.RealStep.le b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Endorelation.setLike _

end endorelation.sedenion.ge
