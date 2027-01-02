import Mathlib.Data.Fintype.Pi
import Odbas

/-! (𝔹, ∧) -/

namespace endorelation.bool.and
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Bool.and) := by decide
theorem empty : ¬ Empty (Odbas.rel Bool.and) := by decide
theorem identity : ¬ Identity (Odbas.rel Bool.and) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Bool.and) := by decide
theorem reflexive : ¬ Reflexive (Odbas.rel Bool.and) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Bool.and) := by decide
theorem coreflexive : Coreflexive (Odbas.rel Bool.and) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Bool.and) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive (Odbas.rel Bool.and) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive (Odbas.rel Bool.and) := by decide
theorem symmetric : Endorelation.Symmetric (Odbas.rel Bool.and) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Bool.and) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Bool.and) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Bool.and) := by decide
theorem transitive : Transitive (Odbas.rel Bool.and) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Bool.and) := by decide
theorem cotransitive : ¬ Cotransitive (Odbas.rel Bool.and) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Bool.and) := by decide
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability (Odbas.rel Bool.and) :=
  by decide
theorem left_total : ¬ LeftTotal (Odbas.rel Bool.and) := by decide
theorem right_total : ¬ RightTotal (Odbas.rel Bool.and) := by decide
theorem left_unique : LeftUnique (Odbas.rel Bool.and) := by decide
theorem right_unique : RightUnique (Odbas.rel Bool.and) := by decide
theorem left_euclidean : LeftEuclidean (Odbas.rel Bool.and) := by decide
theorem right_euclidean : RightEuclidean (Odbas.rel Bool.and) := by decide
theorem downward_directed : ¬ DownwardDirected (Odbas.rel Bool.and) := by decide
theorem dense : Dense (Odbas.rel Bool.and) := by decide
theorem complete : ¬ Complete (Odbas.rel Bool.and) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Bool.and) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Bool.and) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Bool.and) := by decide
theorem has_least : ¬ HasLeast (Odbas.rel Bool.and) := by decide
theorem has_greatest : ¬ HasGreatest (Odbas.rel Bool.and) := by decide
theorem ferrers : Ferrers (Odbas.rel Bool.and) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Bool.and) := by decide
theorem difunctional : Difunctional (Odbas.rel Bool.and) := by decide
theorem upward_directed : ¬ UpwardDirected (Odbas.rel Bool.and) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair (Odbas.rel Bool.and) :=
  fun h => by
  obtain ⟨_, _, _, r⟩ := h fun _ => false
  exact absurd r (by decide)

theorem set_like : Endorelation.SetLike (Odbas.rel Bool.and) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, has-increasing-pair, subsets-have-least

theorem rigid : Endorelation.Rigid (Odbas.rel Bool.and) :=
  by decide

end endorelation.bool.and
