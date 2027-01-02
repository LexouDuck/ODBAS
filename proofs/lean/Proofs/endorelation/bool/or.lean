import Mathlib.Data.Fintype.Pi
import Odbas
import Odbas.Listed

/-! (𝔹, ∨) -/

namespace endorelation.bool.or
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Bool.or) := by decide
theorem empty : ¬ Empty (Odbas.rel Bool.or) := by decide
theorem identity : ¬ Identity (Odbas.rel Bool.or) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Bool.or) := by decide
theorem reflexive : ¬ Reflexive (Odbas.rel Bool.or) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Bool.or) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Bool.or) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Bool.or) := by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive (Odbas.rel Bool.or) := by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive (Odbas.rel Bool.or) := by decide
theorem symmetric : Endorelation.Symmetric (Odbas.rel Bool.or) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Bool.or) := by decide
theorem anti_symmetric : ¬ AntiSymmetric (Odbas.rel Bool.or) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Bool.or) := by decide
theorem transitive : ¬ Transitive (Odbas.rel Bool.or) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Bool.or) := by decide
theorem cotransitive : Cotransitive (Odbas.rel Bool.or) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Bool.or) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability (Odbas.rel Bool.or) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Bool.or) := by decide
theorem right_total : RightTotal (Odbas.rel Bool.or) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Bool.or) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Bool.or) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Bool.or) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Bool.or) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Bool.or) := by decide
theorem dense : Dense (Odbas.rel Bool.or) := by decide
theorem complete : Complete (Odbas.rel Bool.or) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Bool.or) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Bool.or) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Bool.or) := by decide
theorem has_least : HasLeast (Odbas.rel Bool.or) := by decide
theorem has_greatest : HasGreatest (Odbas.rel Bool.or) := by decide
theorem ferrers : Ferrers (Odbas.rel Bool.or) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Bool.or) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Bool.or) := by decide
theorem upward_directed : UpwardDirected (Odbas.rel Bool.or) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair (Odbas.rel Bool.or) := fun h => by
  obtain ⟨_, _, _, r⟩ := h fun _ => false
  exact absurd r (by decide)

theorem set_like : Endorelation.SetLike (Odbas.rel Bool.or) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, has-increasing-pair, subsets-have-least

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Bool.or) :=
  fun _ _ => ⟨[false, true], fun x _ _ => by cases x <;> decide⟩

theorem dedekind_complete : Endorelation.DedekindComplete (Odbas.rel Bool.or) :=
  Listed.dedekind_complete [false, true] (fun x => by cases x <;> decide) (by decide)

theorem rigid : Endorelation.Rigid (Odbas.rel Bool.or) :=
  by decide

theorem has_joins : Endorelation.HasJoins (Odbas.rel Bool.or) :=
  by decide

theorem has_meets : Endorelation.HasMeets (Odbas.rel Bool.or) :=
  by decide

end endorelation.bool.or
