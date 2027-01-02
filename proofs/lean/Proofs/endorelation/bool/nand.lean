import Mathlib.Data.Fintype.Pi
import Odbas
import Odbas.Listed

/-! (𝔹, ⊼) -/

namespace endorelation.bool.nand
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Bool.nand) := by decide
theorem empty : ¬ Empty (Odbas.rel Odbas.Bool.nand) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Bool.nand) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Bool.nand) := by decide
theorem reflexive : ¬ Reflexive (Odbas.rel Odbas.Bool.nand) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Odbas.Bool.nand) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Bool.nand) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Odbas.Bool.nand) := by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive (Odbas.rel Odbas.Bool.nand) := by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive (Odbas.rel Odbas.Bool.nand) := by decide
theorem symmetric : Endorelation.Symmetric (Odbas.rel Odbas.Bool.nand) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Odbas.Bool.nand) := by decide
theorem anti_symmetric : ¬ AntiSymmetric (Odbas.rel Odbas.Bool.nand) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Odbas.Bool.nand) := by decide
theorem transitive : ¬ Transitive (Odbas.rel Odbas.Bool.nand) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Bool.nand) := by decide
theorem cotransitive : Cotransitive (Odbas.rel Odbas.Bool.nand) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Bool.nand) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability (Odbas.rel Odbas.Bool.nand) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Bool.nand) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Bool.nand) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Bool.nand) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Bool.nand) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Bool.nand) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Bool.nand) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Odbas.Bool.nand) := by decide
theorem dense : Dense (Odbas.rel Odbas.Bool.nand) := by decide
theorem complete : Complete (Odbas.rel Odbas.Bool.nand) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Odbas.Bool.nand) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Bool.nand) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Odbas.Bool.nand) := by decide
theorem has_least : HasLeast (Odbas.rel Odbas.Bool.nand) := by decide
theorem has_greatest : HasGreatest (Odbas.rel Odbas.Bool.nand) := by decide
theorem ferrers : Ferrers (Odbas.rel Odbas.Bool.nand) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Odbas.Bool.nand) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Bool.nand) := by decide
theorem upward_directed : UpwardDirected (Odbas.rel Odbas.Bool.nand) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair (Odbas.rel Odbas.Bool.nand) :=
  fun h => by
  obtain ⟨_, _, _, r⟩ := h fun _ => true
  exact absurd r (by decide)

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Bool.nand) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, has-increasing-pair, subsets-have-least

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Bool.nand) :=
  fun _ _ => ⟨[false, true], fun x _ _ => by cases x <;> decide⟩

theorem dedekind_complete : Endorelation.DedekindComplete (Odbas.rel Odbas.Bool.nand) :=
  Listed.dedekind_complete [false, true] (fun x => by cases x <;> decide) (by decide)

theorem rigid : Endorelation.Rigid (Odbas.rel Odbas.Bool.nand) :=
  by decide

theorem has_joins : Endorelation.HasJoins (Odbas.rel Odbas.Bool.nand) :=
  by decide

theorem has_meets : Endorelation.HasMeets (Odbas.rel Odbas.Bool.nand) :=
  by decide

end endorelation.bool.nand
