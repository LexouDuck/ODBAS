import Odbas

/-! (𝕋, ≤) -/

namespace endorelation.trit.le
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Trit.le) := by decide
theorem empty : ¬ Endorelation.Empty (Odbas.rel Odbas.Trit.le) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Trit.le) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Trit.le) := by decide
theorem reflexive : Reflexive (Odbas.rel Odbas.Trit.le) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Odbas.Trit.le) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Trit.le) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Odbas.Trit.le) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive (Odbas.rel Odbas.Trit.le) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive (Odbas.rel Odbas.Trit.le) := by decide
theorem symmetric : ¬ Symmetric (Odbas.rel Odbas.Trit.le) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Odbas.Trit.le) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Trit.le) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Odbas.Trit.le) := by decide
theorem transitive : Transitive (Odbas.rel Odbas.Trit.le) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Trit.le) := by decide
theorem cotransitive : Cotransitive (Odbas.rel Odbas.Trit.le) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Trit.le) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability (Odbas.rel Odbas.Trit.le) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Trit.le) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Trit.le) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Trit.le) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Trit.le) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Trit.le) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Trit.le) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Trit.le) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Odbas.Trit.le) := by decide
theorem upward_directed : UpwardDirected (Odbas.rel Odbas.Trit.le) := by decide
theorem dense : Dense (Odbas.rel Odbas.Trit.le) := by decide
theorem complete : Complete (Odbas.rel Odbas.Trit.le) := by decide
theorem comparable : Comparable (Odbas.rel Odbas.Trit.le) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Trit.le) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Odbas.Trit.le) := by decide
theorem ferrers : Ferrers (Odbas.rel Odbas.Trit.le) := by decide
theorem semitransitive : Semitransitive (Odbas.rel Odbas.Trit.le) := by decide
theorem has_least : HasLeast (Odbas.rel Odbas.Trit.le) := by decide
theorem has_greatest : HasGreatest (Odbas.rel Odbas.Trit.le) := by decide

theorem has_increasing_pair : Endorelation.HasIncreasingPair (Odbas.rel Odbas.Trit.le) :=
  Endorelation.hasIncreasingPair_of_all
  [.«0», .«1», .«2»] (by decide) (by decide)

theorem subsets_have_least : Endorelation.SubsetsHaveLeast (Odbas.rel Odbas.Trit.le) :=
  fun Z ⟨x, h⟩ => by
  by_cases p : Z .«0»
  · exact ⟨.«0», p, fun n _ => by cases n <;> rfl⟩
  by_cases q : Z .«1»
  · exact ⟨.«1», q, fun n g => by cases n <;> first | rfl | exact (p g).elim⟩
  exact ⟨x, h, fun n g => by
    cases x <;> cases n <;> first | rfl | exact (p g).elim | exact (q g).elim | exact (p h).elim | exact (q h).elim⟩

-- Not proved here, though the rules may settle it: well-founded, compatible, set-like

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Trit.le) :=
  fun _ _ => ⟨[.«0», .«1», .«2»], fun x _ _ => by cases x <;> decide⟩

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Trit.le) :=
  Endorelation.setLike _

end endorelation.trit.le
