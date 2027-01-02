import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.LinearAlgebra.Complex.Module
import Odbas.Moves
import Odbas.RelationMoves
import Odbas.Relations

/-! (ℂ*, >) -/

namespace endorelation.complex_nonzero.gt
open Odbas

private theorem o : Relations.Lines (fun a b : ℂˣ => RealStep.lt b.1 a.1) :=
  Relations.Lines.flip ((RealStep.lines_nonzero (i := Complex.I) one_ne_zero (fun r h => by
    have := congrArg Complex.im h; simp at this) fun _ => Iff.rfl).rename unitsEquivNeZero)
private instance : Nonempty (ℂˣ) := o.some

theorem universal :
    ¬ Endorelation.Universal (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_universal o.toStrict

theorem empty : ¬ Endorelation.Empty (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_empty o.toPair

theorem identity :
    ¬ Endorelation.Identity (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_identity o.toStrict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_anti_identity o.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_reflexive o.toStrict

theorem anti_reflexive :
    Endorelation.AntiReflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.anti_reflexive o.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_coreflexive o.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.anti_coreflexive o.toStrict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_left_quasi_reflexive o.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_right_quasi_reflexive o.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_symmetric o.toPair

theorem asymmetric :
    Endorelation.Asymmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.asymmetric o.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.anti_symmetric o.toStrict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.anti_asymmetric o.toStrict

theorem transitive :
    Endorelation.Transitive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.transitive o.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Chain.not_anti_transitive o.toChain

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.quasi_transitive o.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total :
    Endorelation.LeftTotal (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total :
    Endorelation.RightTotal (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Chain.not_left_unique o.toChain

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Chain.not_right_unique o.toChain

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_left_euclidean o.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_right_euclidean o.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Chain.not_difunctional o.toChain

theorem dense : Endorelation.Dense (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Open.dense o.toOpen

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_comparable o.toStrict

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Pair.not_incomparable o.toPair

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_has_increasing_pair o.toStrict

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_has_least o.toStrict

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_has_greatest o.toStrict

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Strict.not_subsets_have_least o.toStrict

theorem cotransitive :
    ¬ Endorelation.Cotransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_cotransitive o

theorem complete :
    ¬ Endorelation.Complete (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_complete o

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_transitivity_of_incomparability o

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_trichotomous o

theorem ferrers : ¬ Endorelation.Ferrers (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_ferrers o

theorem semitransitive :
    ¬ Endorelation.Semitransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_semitransitive o

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_upward_directed o

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Relations.Lines.not_downward_directed o

theorem set_like : Endorelation.SetLike (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  Endorelation.setLike _

/-- ≤ has a gap at 0 on the line of the real numbers, and none on the line of i. -/
private theorem uneven : ¬ Endorelation.Homogeneous (fun a b : ℂˣ => RealStep.le a.1 b.1) :=
  Moves.not_step (Units.val : ℂˣ → ℂ) Units.val_injective (fun x => x.ne_zero) (fun y h => ⟨Units.mk0 y h, rfl⟩)
    (i := Complex.I) one_ne_zero fun r h => by have := congrArg Complex.im h; simp at this

theorem homogeneous :
    ¬ Endorelation.Homogeneous (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  fun h => uneven (Moves.weak (fun a b => (RealStep.le_iff a.1 b.1).trans (or_congr_right Units.val_injective.eq_iff)) (Moves.conv h))

theorem rigid : ¬ Endorelation.Rigid (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  RelationMoves.step_units.conv.not_rigid

theorem confluent : Endorelation.Confluent (fun a b => Odbas.RealStep.lt b.1 a.1 : ℂˣ → ℂˣ → Prop) :=
  RelationMoves.confluent_gt one_ne_zero Units.val Units.val_injective

end endorelation.complex_nonzero.gt
