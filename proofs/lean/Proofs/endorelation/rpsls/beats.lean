import Odbas

/-! (RPSLS, beats) -/

namespace endorelation.rpsls.beats
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Hand5.beats) := by decide
theorem empty : ¬ Endorelation.Empty (Odbas.rel Odbas.Hand5.beats) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Hand5.beats) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Hand5.beats) := by decide
theorem reflexive : ¬ Reflexive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem anti_reflexive : AntiReflexive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem anti_coreflexive : AntiCoreflexive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem symmetric : ¬ Symmetric (Odbas.rel Odbas.Hand5.beats) := by decide
theorem asymmetric : Asymmetric (Odbas.rel Odbas.Hand5.beats) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Hand5.beats) := by decide
theorem anti_asymmetric : AntiAsymmetric (Odbas.rel Odbas.Hand5.beats) := by decide
theorem transitive : ¬ Transitive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem cotransitive : ¬ Cotransitive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem quasi_transitive : ¬ QuasiTransitive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability (Odbas.rel Odbas.Hand5.beats) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Hand5.beats) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Hand5.beats) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Hand5.beats) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Hand5.beats) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Hand5.beats) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Hand5.beats) := by decide
theorem downward_directed : ¬ DownwardDirected (Odbas.rel Odbas.Hand5.beats) := by decide
theorem dense : ¬ Dense (Odbas.rel Odbas.Hand5.beats) := by decide
theorem complete : Complete (Odbas.rel Odbas.Hand5.beats) := by decide
theorem comparable : ¬ Comparable (Odbas.rel Odbas.Hand5.beats) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Hand5.beats) := by decide
theorem trichotomous : Trichotomous (Odbas.rel Odbas.Hand5.beats) := by decide
theorem ferrers : ¬ Ferrers (Odbas.rel Odbas.Hand5.beats) := by decide
theorem semitransitive : ¬ Semitransitive (Odbas.rel Odbas.Hand5.beats) := by decide
theorem has_least : ¬ HasLeast (Odbas.rel Odbas.Hand5.beats) := by decide
theorem has_greatest : ¬ HasGreatest (Odbas.rel Odbas.Hand5.beats) := by decide

/-- Among all hands, there is none that no other beats. -/
theorem well_founded : ¬ Endorelation.WellFounded (Odbas.rel Odbas.Hand5.beats) := fun h =>
  have ⟨m, _, n⟩ := h (fun _ => True) ⟨.rock, trivial⟩
  have none : ¬ ∃ m, ∀ n, ¬ Odbas.rel Odbas.Hand5.beats n m := by decide
  none ⟨m, fun x => n x trivial⟩
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Hand5.beats) := by decide
theorem upward_directed : ¬ UpwardDirected (Odbas.rel Odbas.Hand5.beats) := by decide

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Hand5.beats) := Endorelation.setLike _

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Hand5.beats) :=
  fun _ _ => ⟨[.rock, .paper, .scissors, .Spock, .lizard], fun x _ _ => by cases x <;> decide⟩

theorem acyclic : ¬ Endorelation.Acyclic (Odbas.rel Odbas.Hand5.beats) :=
  fun h => h .rock (.tail (.tail (.single (b := .scissors) rfl) (c := .paper) rfl) rfl)

/-- The five hands go round, one place forward or back. -/
private def next : Hand5 → Hand5
  | .rock => .paper | .paper => .scissors | .scissors => .Spock | .Spock => .lizard | .lizard => .rock
private def before : Hand5 → Hand5
  | .paper => .rock | .scissors => .paper | .Spock => .scissors | .lizard => .Spock | .rock => .lizard

theorem homogeneous : Endorelation.Homogeneous (Odbas.rel Odbas.Hand5.beats) :=
  fun a b => by
  cases a <;> cases b <;> first
    | exact ⟨id, id, by decide, rfl⟩
    | exact ⟨next, before, by decide, rfl⟩
    | exact ⟨before, next, by decide, rfl⟩
    | exact ⟨fun x => next (next x), fun x => before (before x), by decide, rfl⟩
    | exact ⟨fun x => before (before x), fun x => next (next x), by decide, rfl⟩

theorem circular : ¬ Endorelation.Circular (Odbas.rel Odbas.Hand5.beats) :=
  by decide

end endorelation.rpsls.beats
