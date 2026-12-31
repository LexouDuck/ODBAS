import Odbas.Relations
import Odbas.Slices

/-! (𝕊, ≤) -/

namespace endorelation.sedenion.le
open Odbas Odbas.Hypercomplex

private theorem o : Relations.Lines (RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) := RealStep.lines (i := (up Octonion.i)) one_ne_zero fun r h => not_real (u := (up Octonion.i)) (by ext <;> simp [up, Octonion.i]) r h.symm
private theorem le (a b : Odbas.Sedenion) : RealStep.le a b ↔ RealStep.lt a b ∨ a = b := RealStep.le_iff a b

theorem universal :
    ¬ Endorelation.Universal (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_universal le o.toOpen

theorem empty :
    ¬ Endorelation.Empty (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_empty le o.toOpen

theorem identity :
    ¬ Endorelation.Identity (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_identity le o.toOpen

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_identity le o.toOpen

theorem reflexive :
    Endorelation.Reflexive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.reflexive le o.toOpen

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_reflexive le o.toOpen

theorem coreflexive :
    ¬ Endorelation.Coreflexive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_coreflexive le o.toOpen

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_coreflexive le o.toOpen

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.left_quasi_reflexive le o.toOpen

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.right_quasi_reflexive le o.toOpen

theorem symmetric :
    ¬ Endorelation.Symmetric (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_symmetric le o.toOpen

theorem asymmetric :
    ¬ Endorelation.Asymmetric (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_asymmetric le o.toOpen

theorem anti_symmetric :
    Endorelation.AntiSymmetric (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.anti_symmetric le o.toOpen

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_asymmetric le o.toOpen

theorem transitive :
    Endorelation.Transitive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.transitive le o.toOpen

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_anti_transitive le o.toOpen

theorem quasi_transitive :
    Endorelation.QuasiTransitive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.quasi_transitive le o.toOpen

theorem well_founded :
    ¬ Endorelation.WellFounded (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_well_founded le o.toOpen

theorem left_total :
    Endorelation.LeftTotal (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.left_total le o.toOpen

theorem right_total :
    Endorelation.RightTotal (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.right_total le o.toOpen

theorem left_unique :
    ¬ Endorelation.LeftUnique (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_left_unique le o.toOpen

theorem right_unique :
    ¬ Endorelation.RightUnique (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_right_unique le o.toOpen

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_left_euclidean le o.toOpen

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_right_euclidean le o.toOpen

theorem difunctional :
    ¬ Endorelation.Difunctional (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_difunctional le o.toOpen

theorem dense : Endorelation.Dense (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.dense le o.toOpen

theorem incomparable :
    ¬ Endorelation.Incomparable (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_incomparable le o.toOpen

theorem trichotomous :
    ¬ Endorelation.Trichotomous (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_trichotomous le o.toOpen

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_has_increasing_pair le o.toOpen

theorem has_least :
    ¬ Endorelation.HasLeast (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_has_least le o.toOpen

theorem has_greatest :
    ¬ Endorelation.HasGreatest (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_has_greatest le o.toOpen

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.Weak.not_subsets_have_least le o.toOpen

theorem cotransitive :
    ¬ Endorelation.Cotransitive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_cotransitive le o

theorem complete :
    ¬ Endorelation.Complete (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_complete le o

theorem comparable :
    ¬ Endorelation.Comparable (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_comparable le o

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_transitivity_of_incomparability le o

theorem ferrers :
    ¬ Endorelation.Ferrers (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_ferrers le o

theorem semitransitive :
    ¬ Endorelation.Semitransitive (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_semitransitive le o

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_upward_directed le o

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Lines.Weak.not_downward_directed le o

theorem set_like :
    Endorelation.SetLike (Odbas.RealStep.le : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Endorelation.setLike _

end endorelation.sedenion.le
