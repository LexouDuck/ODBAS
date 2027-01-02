import Odbas
import Odbas.Listed
import Odbas.RelationMoves

/-! (K₃, ⊑) -/

namespace endorelation.kleene.le_known
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem empty : ¬ Endorelation.Empty (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem reflexive : Reflexive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem symmetric : ¬ Endorelation.Symmetric (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem transitive : Transitive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem cotransitive : ¬ Cotransitive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability (Odbas.rel Odbas.Kleene.leKnown) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem upward_directed : ¬ UpwardDirected (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem dense : Dense (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem complete : ¬ Complete (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem ferrers : ¬ Ferrers (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem has_least : HasLeast (Odbas.rel Odbas.Kleene.leKnown) := by decide
theorem has_greatest : ¬ HasGreatest (Odbas.rel Odbas.Kleene.leKnown) := by decide

theorem has_increasing_pair : Endorelation.HasIncreasingPair (Odbas.rel Odbas.Kleene.leKnown) :=
  Endorelation.hasIncreasingPair_of_all [.T, .U, .F] (by decide) (by decide)

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Kleene.leKnown) := Endorelation.setLike _

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Kleene.leKnown) :=
  fun _ _ => ⟨[.T, .U, .F], fun x _ _ => by cases x <;> decide⟩

theorem dedekind_complete : Endorelation.DedekindComplete (Odbas.rel Odbas.Kleene.leKnown) :=
  Listed.dedekind_complete [.T, .U, .F] (fun x => by cases x <;> decide) (by decide)

theorem rigid : ¬ Endorelation.Rigid (Odbas.rel Odbas.Kleene.leKnown) :=
  (RelationMoves.twice (fun | .T => .F | .U => .U | .F => .T) (by decide) (by decide) .T (by decide)).not_rigid

theorem has_meets : Endorelation.HasMeets (Odbas.rel Odbas.Kleene.leKnown) :=
  by decide

theorem confluent : ¬ Endorelation.Confluent (Odbas.rel Odbas.Kleene.leKnown) :=
  fun h => by
    have stay : ∀ x y, x ≠ .U → Relation.TransGen (rel Kleene.leKnown) x y → y = x := fun x y n l => by
      have one : ∀ x y, x ≠ .U → rel Kleene.leKnown x y → y = x := by decide
      induction l with
      | single k => exact one _ _ n k
      | tail _ k ih => subst ih; exact one _ _ n k
    obtain ⟨d, p, q⟩ := h .U .T .F (.inr (.single (by decide))) (.inr (.single (by decide)))
    have a : d = .T := p.elim Eq.symm (stay _ _ (by decide))
    have b : d = .F := q.elim Eq.symm (stay _ _ (by decide))
    exact absurd (a.symm.trans b) (by decide)

end endorelation.kleene.le_known
