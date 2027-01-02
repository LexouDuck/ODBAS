import Odbas.Between
import Odbas.Complete
import Odbas.Moves
import Odbas.RelationMoves
import Odbas.Relations
import Odbas.Slices

/-! (𝕊*, ≥) -/

namespace endorelation.sedenion_nonzero.ge
open Odbas Odbas.Hypercomplex

private theorem o : Relations.Lines (fun a b : {x : Odbas.Sedenion // x ≠ 0} => RealStep.lt b.1 a.1) :=
  Relations.Lines.flip (RealStep.lines_nonzero (i := up Octonion.i) one_ne_zero (fun r h => not_real (u := up Octonion.i) (by ext <;> simp [up, Octonion.i]) r h.symm) fun _ => Iff.rfl)
private instance : Nonempty ({x : Odbas.Sedenion // x ≠ 0}) := o.some
private theorem le (a b : {x : Odbas.Sedenion // x ≠ 0}) : RealStep.le b.1 a.1 ↔ RealStep.lt b.1 a.1 ∨ a = b :=
  (RealStep.le_iff _ _).trans (or_congr_right (eq_comm.trans Subtype.ext_iff.symm))

theorem universal :
    ¬ Endorelation.Universal (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_universal le o.toPair

theorem empty :
    ¬ Endorelation.Empty (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_empty le o.toStrict

theorem identity :
    ¬ Endorelation.Identity (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_identity le o.toPair

theorem anti_identity :
    ¬ Endorelation.AntiIdentity (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_identity le o.toStrict

theorem reflexive :
    Endorelation.Reflexive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.reflexive le o.toStrict

theorem anti_reflexive :
    ¬ Endorelation.AntiReflexive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_reflexive le o.toStrict

theorem coreflexive :
    ¬ Endorelation.Coreflexive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_coreflexive le o.toPair

theorem anti_coreflexive :
    ¬ Endorelation.AntiCoreflexive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_coreflexive le o.toStrict

theorem left_quasi_reflexive :
    Endorelation.LeftQuasiReflexive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.left_quasi_reflexive le o.toStrict

theorem right_quasi_reflexive :
    Endorelation.RightQuasiReflexive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.right_quasi_reflexive le o.toStrict

theorem symmetric :
    ¬ Endorelation.Symmetric (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_symmetric le o.toPair

theorem asymmetric :
    ¬ Endorelation.Asymmetric (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_asymmetric le o.toStrict

theorem anti_symmetric :
    Endorelation.AntiSymmetric (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.anti_symmetric le o.toStrict

theorem anti_asymmetric :
    ¬ Endorelation.AntiAsymmetric (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_asymmetric le o.toStrict

theorem transitive :
    Endorelation.Transitive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.transitive le o.toStrict

theorem anti_transitive :
    ¬ Endorelation.AntiTransitive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_anti_transitive le o.toStrict

theorem quasi_transitive :
    Endorelation.QuasiTransitive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.quasi_transitive le o.toStrict

theorem well_founded :
    ¬ Endorelation.WellFounded (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_well_founded le o.toStrict

theorem left_total :
    Endorelation.LeftTotal (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.left_total le o.toStrict

theorem right_total :
    Endorelation.RightTotal (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.right_total le o.toStrict

theorem left_unique :
    ¬ Endorelation.LeftUnique (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_left_unique le o.toPair

theorem right_unique :
    ¬ Endorelation.RightUnique (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_right_unique le o.toPair

theorem left_euclidean :
    ¬ Endorelation.LeftEuclidean (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_left_euclidean le o.toPair

theorem right_euclidean :
    ¬ Endorelation.RightEuclidean (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_right_euclidean le o.toPair

theorem difunctional :
    ¬ Endorelation.Difunctional (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Pair.Weak.not_difunctional le o.toPair

theorem dense :
    Endorelation.Dense (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.dense le o.toStrict

theorem comparable :
    ¬ Endorelation.Comparable (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_comparable le o

theorem incomparable :
    ¬ Endorelation.Incomparable (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_incomparable le o.toStrict

theorem has_increasing_pair :
    ¬ Endorelation.HasIncreasingPair (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.Weak.not_has_increasing_pair le o.toOpen

theorem has_least :
    ¬ Endorelation.HasLeast (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.Weak.not_has_least le o.toOpen

theorem has_greatest :
    ¬ Endorelation.HasGreatest (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.Weak.not_has_greatest le o.toOpen

theorem subsets_have_least :
    ¬ Endorelation.SubsetsHaveLeast (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Open.Weak.not_subsets_have_least le o.toOpen

theorem cotransitive :
    ¬ Endorelation.Cotransitive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_cotransitive le o

theorem complete :
    ¬ Endorelation.Complete (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_complete le o

theorem transitivity_of_incomparability :
    ¬ Endorelation.TransitivityOfIncomparability (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_transitivity_of_incomparability le o

theorem trichotomous :
    ¬ Endorelation.Trichotomous (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Strict.Weak.not_trichotomous le o.toStrict

theorem ferrers :
    ¬ Endorelation.Ferrers (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_ferrers le o

theorem semitransitive :
    ¬ Endorelation.Semitransitive (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_semitransitive le o

theorem upward_directed :
    ¬ Endorelation.UpwardDirected (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_upward_directed le o

theorem downward_directed :
    ¬ Endorelation.DownwardDirected (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Relations.Lines.Weak.not_downward_directed le o

theorem set_like :
    Endorelation.SetLike (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Endorelation.setLike _

theorem locally_finite :
    ¬ Endorelation.LocallyFinite (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Between.conv (Between.not_step (Subtype.val : {x : Odbas.Sedenion // x ≠ 0} → Odbas.Sedenion) fun r h => ⟨⟨r • 1, Between.real_ne_zero h⟩, rfl⟩)

/-- ≤ has a gap at 0 on the line of the real numbers, and none on the line of i. -/
private theorem uneven : ¬ Endorelation.Homogeneous (fun a b : {x : Odbas.Sedenion // x ≠ 0} => RealStep.le a.1 b.1) :=
  Moves.not_step (Subtype.val : {x : Odbas.Sedenion // x ≠ 0} → Odbas.Sedenion) Subtype.val_injective (fun x => x.2) (fun y h => ⟨⟨y, h⟩, rfl⟩)
    (i := (⟨⟨⟨0, 1, 0, 0⟩, 0⟩, 0⟩ : Odbas.Sedenion)) one_ne_zero fun r h => by have := congrArg (·.1.1.imI) h; simp at this

theorem homogeneous :
    ¬ Endorelation.Homogeneous (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  fun h => uneven (Moves.conv h)

theorem dedekind_complete :
    ¬ Endorelation.DedekindComplete (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  Complete.not_step_ge (Subtype.val : {x : Odbas.Sedenion // x ≠ 0} → Odbas.Sedenion) (fun x => x.2) (fun y h => ⟨⟨y, h⟩, rfl⟩)

theorem rigid :
    ¬ Endorelation.Rigid (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  ((RelationMoves.step one_ne_zero).weak (W := fun a b => RealStep.le a.1 b.1) fun _ _ => (RealStep.le_iff _ _).trans (or_congr_right Subtype.ext_iff.symm)).conv.not_rigid

theorem confluent :
    Endorelation.Confluent (fun a b => Odbas.RealStep.le b.1 a.1 : {x : Odbas.Sedenion // x ≠ 0} → {x : Odbas.Sedenion // x ≠ 0} → Prop) :=
  RelationMoves.confluent_ge one_ne_zero Subtype.val Subtype.val_injective

end endorelation.sedenion_nonzero.ge
