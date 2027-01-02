import Odbas
import Odbas.Listed
import Odbas.RelationMoves

/-! (B₄, ⊑) -/

namespace endorelation.belnap.le_known
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem empty : ¬ Endorelation.Empty (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem reflexive : Reflexive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem symmetric : ¬ Endorelation.Symmetric (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem transitive : Transitive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem circular : ¬ Circular (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem cotransitive : ¬ Cotransitive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability (Odbas.rel Odbas.Belnap.leKnown) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem upward_directed : UpwardDirected (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem dense : Dense (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem complete : ¬ Complete (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem ferrers : ¬ Ferrers (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem has_least : HasLeast (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem has_greatest : HasGreatest (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem has_joins : HasJoins (Odbas.rel Odbas.Belnap.leKnown) := by decide
theorem has_meets : HasMeets (Odbas.rel Odbas.Belnap.leKnown) := by decide

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Belnap.leKnown) :=
  Endorelation.setLike _

theorem has_increasing_pair : Endorelation.HasIncreasingPair (Odbas.rel Odbas.Belnap.leKnown) :=
  Endorelation.hasIncreasingPair_of_all [.T, .B, .N, .F] (by decide) (by decide)

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Belnap.leKnown) :=
  fun _ _ => ⟨[.T, .B, .N, .F], fun x _ _ => by cases x <;> decide⟩

theorem dedekind_complete : Endorelation.DedekindComplete (Odbas.rel Odbas.Belnap.leKnown) :=
  Listed.dedekind_complete [.T, .B, .N, .F] (fun x => by cases x <;> decide) (by decide)

theorem rigid : ¬ Endorelation.Rigid (Odbas.rel Odbas.Belnap.leKnown) :=
  (RelationMoves.twice Belnap.not (by decide) (by decide) .T (by decide)).not_rigid

end endorelation.belnap.le_known
