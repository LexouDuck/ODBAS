import Odbas
import Odbas.RelationMoves

/-! (𝔹, ⤃) -/

namespace endorelation.bool.nimp
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Bool.nimp) := by decide
theorem empty : ¬ Empty (Odbas.rel Odbas.Bool.nimp) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Bool.nimp) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Bool.nimp) := by decide
theorem reflexive : ¬ Reflexive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem anti_reflexive : AntiReflexive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem anti_coreflexive : AntiCoreflexive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem symmetric : ¬ Endorelation.Symmetric (Odbas.rel Odbas.Bool.nimp) := by decide
theorem asymmetric : Asymmetric (Odbas.rel Odbas.Bool.nimp) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Bool.nimp) := by decide
theorem anti_asymmetric : AntiAsymmetric (Odbas.rel Odbas.Bool.nimp) := by decide
theorem transitive : Transitive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem anti_transitive : AntiTransitive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem cotransitive : Cotransitive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability (Odbas.rel Odbas.Bool.nimp) :=
  by decide
theorem left_total : ¬ LeftTotal (Odbas.rel Odbas.Bool.nimp) := by decide
theorem right_total : ¬ RightTotal (Odbas.rel Odbas.Bool.nimp) := by decide
theorem left_unique : LeftUnique (Odbas.rel Odbas.Bool.nimp) := by decide
theorem right_unique : RightUnique (Odbas.rel Odbas.Bool.nimp) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Bool.nimp) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Bool.nimp) := by decide
theorem downward_directed : ¬ DownwardDirected (Odbas.rel Odbas.Bool.nimp) := by decide
theorem dense : ¬ Dense (Odbas.rel Odbas.Bool.nimp) := by decide
theorem complete : Complete (Odbas.rel Odbas.Bool.nimp) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Odbas.Bool.nimp) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Bool.nimp) := by decide
theorem trichotomous : Trichotomous (Odbas.rel Odbas.Bool.nimp) := by decide
theorem has_least : ¬ HasLeast (Odbas.rel Odbas.Bool.nimp) := by decide
theorem has_greatest : ¬ HasGreatest (Odbas.rel Odbas.Bool.nimp) := by decide
theorem ferrers : Ferrers (Odbas.rel Odbas.Bool.nimp) := by decide
theorem semitransitive : Semitransitive (Odbas.rel Odbas.Bool.nimp) := by decide
theorem difunctional : Difunctional (Odbas.rel Odbas.Bool.nimp) := by decide
theorem upward_directed : ¬ UpwardDirected (Odbas.rel Odbas.Bool.nimp) := by decide
theorem well_founded : Endorelation.WellFounded (Odbas.rel Odbas.Bool.nimp) := by intros; grind

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Bool.nimp) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, has-increasing-pair, subsets-have-least

theorem conversely_well_founded : Endorelation.ConverselyWellFounded (Odbas.rel Odbas.Bool.nimp) :=
  RelationMoves.ends (by decide) (by decide)

theorem circular : Endorelation.Circular (Odbas.rel Odbas.Bool.nimp) :=
  by decide

end endorelation.bool.nimp
