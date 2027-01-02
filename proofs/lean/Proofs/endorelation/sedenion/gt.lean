import Odbas.Moves
import Odbas.RelationMoves
import Odbas.Relations
import Odbas.Slices

/-! (𝕊, >) -/

namespace endorelation.sedenion.gt
open Odbas Odbas.Hypercomplex

private theorem o' : Relations.Lines (RealStep.lt : Odbas.Sedenion → Odbas.Sedenion → Prop) := RealStep.lines (i := (up Octonion.i)) one_ne_zero fun r h => not_real (u := (up Octonion.i)) (by ext <;> simp [up, Octonion.i]) r h.symm
private theorem o : Relations.Lines (fun a b : Odbas.Sedenion => RealStep.lt b a) := o'.flip

theorem universal :
    ¬ Endorelation.Universal (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_universal o.toStrict

theorem empty :
    ¬ Endorelation.Empty (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_empty o.toPair

theorem identity :
    ¬ Endorelation.Identity (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_identity o.toStrict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_anti_identity o.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_reflexive o.toStrict

theorem anti_reflexive :
    Endorelation.AntiReflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.anti_reflexive o.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_coreflexive o.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.anti_coreflexive o.toStrict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_left_quasi_reflexive o.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_right_quasi_reflexive o.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_symmetric o.toPair

theorem asymmetric :
    Endorelation.Asymmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.asymmetric o.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.anti_symmetric o.toStrict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.anti_asymmetric o.toStrict

theorem transitive :
    Endorelation.Transitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.transitive o.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Chain.not_anti_transitive o.toChain

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.quasi_transitive o.toStrict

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
  Relations.Chain.not_left_unique o.toChain

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Chain.not_right_unique o.toChain

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_left_euclidean o.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_right_euclidean o.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Chain.not_difunctional o.toChain

theorem dense :
    Endorelation.Dense (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Open.dense o.toOpen

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_comparable o.toStrict

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Pair.not_incomparable o.toPair

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_has_increasing_pair o.toStrict

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_has_least o.toStrict

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_has_greatest o.toStrict

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Relations.Strict.not_subsets_have_least o.toStrict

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

theorem homogeneous :
    Endorelation.Homogeneous (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  Moves.conv Moves.step

theorem confluent :
    Endorelation.Confluent (fun a b => Odbas.RealStep.lt b a : Odbas.Sedenion → Odbas.Sedenion → Prop) :=
  RelationMoves.confluent_gt one_ne_zero id fun _ _ h => h

end endorelation.sedenion.gt
