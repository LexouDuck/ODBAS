import Odbas
import Odbas.Listed
import Odbas.RelationMoves

/-! (M₃, ≤) -/

namespace endorelation.m3.le
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Diamond.le) := by decide
theorem empty : ¬ Endorelation.Empty (Odbas.rel Odbas.Diamond.le) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Diamond.le) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Diamond.le) := by decide
theorem reflexive : Reflexive (Odbas.rel Odbas.Diamond.le) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Odbas.Diamond.le) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Diamond.le) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Odbas.Diamond.le) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive (Odbas.rel Odbas.Diamond.le) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive (Odbas.rel Odbas.Diamond.le) := by decide
theorem symmetric : ¬ Endorelation.Symmetric (Odbas.rel Odbas.Diamond.le) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Odbas.Diamond.le) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Diamond.le) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Odbas.Diamond.le) := by decide
theorem transitive : Transitive (Odbas.rel Odbas.Diamond.le) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Diamond.le) := by decide
theorem cotransitive : ¬ Cotransitive (Odbas.rel Odbas.Diamond.le) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Diamond.le) := by decide
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability (Odbas.rel Odbas.Diamond.le) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Diamond.le) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Diamond.le) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Diamond.le) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Diamond.le) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Diamond.le) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Diamond.le) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Diamond.le) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Odbas.Diamond.le) := by decide
theorem upward_directed : UpwardDirected (Odbas.rel Odbas.Diamond.le) := by decide
theorem dense : Dense (Odbas.rel Odbas.Diamond.le) := by decide
theorem complete : ¬ Complete (Odbas.rel Odbas.Diamond.le) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Odbas.Diamond.le) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Diamond.le) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Odbas.Diamond.le) := by decide
theorem ferrers : ¬ Ferrers (Odbas.rel Odbas.Diamond.le) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Odbas.Diamond.le) := by decide
theorem has_least : HasLeast (Odbas.rel Odbas.Diamond.le) := by decide
theorem has_greatest : HasGreatest (Odbas.rel Odbas.Diamond.le) := by decide

theorem has_increasing_pair : Endorelation.HasIncreasingPair (Odbas.rel Odbas.Diamond.le) :=
  hasIncreasingPair_of_all
  [.«0», .a, .b, .c, .«1»] (by decide) (by decide)

-- Not proved here, though the rules may settle it: well-founded, compatible, set-like, subsets-have-least

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Diamond.le) :=
  fun _ _ => ⟨[.«0», .a, .b, .c, .«1»], fun x _ _ => by cases x <;> decide⟩

theorem dedekind_complete : Endorelation.DedekindComplete (Odbas.rel Odbas.Diamond.le) :=
  Listed.dedekind_complete [.«0», .a, .b, .c, .«1»] (fun x => by cases x <;> decide) (by decide)

theorem rigid : ¬ Endorelation.Rigid (Odbas.rel Odbas.Diamond.le) :=
  (RelationMoves.twice (fun | .a => .b | .b => .a | x => x) (fun a => by cases a <;> rfl) (fun a b => by cases a <;> cases b <;> decide) .a (by decide)).not_rigid

theorem has_joins : Endorelation.HasJoins (Odbas.rel Odbas.Diamond.le) :=
  by decide

theorem has_meets : Endorelation.HasMeets (Odbas.rel Odbas.Diamond.le) :=
  by decide

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Diamond.le) :=
  Endorelation.setLike _

end endorelation.m3.le
