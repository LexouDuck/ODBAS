import Odbas.Moves
import Odbas.RelationMoves
import Odbas.Relations
import Odbas.Slices

/-! (𝕊*, >) -/

namespace endorelation.sedenion_nonzero.gt
open Odbas Odbas.Hypercomplex

private theorem o : Relations.Lines (fun a b : {x : Odbas.Sedenion // x ≠ 0} => RealStep.lt b.1 a.1) :=
  Relations.Lines.flip (RealStep.lines_nonzero (i := up Octonion.i) one_ne_zero (fun r h => not_real (u := up Octonion.i) (by ext <;> simp [up, Octonion.i]) r h.symm) fun _ => Iff.rfl)
private instance : Nonempty ({x : Odbas.Sedenion // x ≠ 0}) := o.some

theorem universal :
    ¬ Endorelation.Universal (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_universal o.toStrict

theorem empty :
    ¬ Endorelation.Empty (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_empty o.toPair

theorem identity :
    ¬ Endorelation.Identity (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_identity o.toStrict

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_anti_identity o.toPair

theorem reflexive :
    ¬ Endorelation.Reflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_reflexive o.toStrict

theorem anti_reflexive :
    Endorelation.AntiReflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.anti_reflexive o.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_coreflexive o.toPair

theorem anti_coreflexive :
    Endorelation.AntiCoreflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.anti_coreflexive o.toStrict

theorem left_quasi_reflexive :
    ¬ Endorelation.LeftQuasiReflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_left_quasi_reflexive o.toPair

theorem right_quasi_reflexive :
    ¬ Endorelation.RightQuasiReflexive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_right_quasi_reflexive o.toPair

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_symmetric o.toPair

theorem asymmetric :
    Endorelation.Asymmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.asymmetric o.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.anti_symmetric o.toStrict

theorem anti_asymmetric :
    Endorelation.AntiAsymmetric (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.anti_asymmetric o.toStrict

theorem transitive :
    Endorelation.Transitive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.transitive o.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Chain.not_anti_transitive o.toChain

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.quasi_transitive o.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.not_well_founded o.toOpen

theorem left_total :
    Endorelation.LeftTotal (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.left_total o.toOpen

theorem right_total :
    Endorelation.RightTotal (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.right_total o.toOpen

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Chain.not_left_unique o.toChain

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Chain.not_right_unique o.toChain

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_left_euclidean o.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_right_euclidean o.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Chain.not_difunctional o.toChain

theorem dense :
    Endorelation.Dense (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.dense o.toOpen

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_comparable o.toStrict

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.not_incomparable o.toPair

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_increasing_pair o.toStrict

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_least o.toStrict

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_has_greatest o.toStrict

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.not_subsets_have_least o.toStrict

theorem cotransitive :
    ¬ Endorelation.Cotransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_cotransitive o

theorem complete :
    ¬ Endorelation.Complete (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_complete o

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_transitivity_of_incomparability o

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_trichotomous o

theorem ferrers :
    ¬ Endorelation.Ferrers (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_ferrers o

theorem semitransitive :
    ¬ Endorelation.Semitransitive (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_semitransitive o

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_upward_directed o

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.not_downward_directed o

theorem set_like :
    Endorelation.SetLike (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Endorelation.setLike _

/-- ≤ has a gap at 0 on the line of the real numbers, and none on the line of i. -/
private theorem uneven : ¬ Endorelation.Homogeneous (fun a b : {x : Odbas.Sedenion // x ≠ 0} => RealStep.le a.1 b.1) :=
  Moves.not_step (Subtype.val : {x : Odbas.Sedenion // x ≠ 0} → Odbas.Sedenion) Subtype.val_injective (fun x => x.2) (fun y h => ⟨⟨y, h⟩, rfl⟩)
    (i := (⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ : Odbas.Sedenion)) one_ne_zero fun r h => by have := congrArg (·.1.1.imI) h; simp at this

theorem homogeneous :
    ¬ Endorelation.Homogeneous (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  fun h => uneven (Moves.weak (fun a b => (RealStep.le_iff a.1 b.1).trans (or_congr_right Subtype.val_injective.eq_iff)) (Moves.conv h))

theorem rigid :
    ¬ Endorelation.Rigid (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  (RelationMoves.step one_ne_zero).conv.not_rigid

theorem confluent :
    Endorelation.Confluent (fun a b => Odbas.RealStep.lt b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  RelationMoves.confluent_gt one_ne_zero Subtype.val Subtype.val_injective

end endorelation.sedenion_nonzero.gt
