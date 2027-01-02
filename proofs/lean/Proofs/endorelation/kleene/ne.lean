import Odbas

/-! (K₃, ≠) -/

namespace endorelation.kleene.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem identity : ¬ Identity ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem anti_identity : AntiIdentity ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem reflexive : ¬ Reflexive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem symmetric : Symmetric ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem transitive : ¬ Transitive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem cotransitive : Cotransitive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem left_total : LeftTotal ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem right_total : RightTotal ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem difunctional : ¬ Difunctional ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem downward_directed : DownwardDirected ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem upward_directed : UpwardDirected ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem dense : Dense ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem complete : Complete ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem comparable : ¬ Comparable ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  by decide
theorem has_least : ¬ HasLeast ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  fun h => by obtain ⟨_, _, _, e⟩ := h fun _ => .T; exact e rfl

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) := Endorelation.setLike _

theorem locally_finite : Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Kleene → Odbas.Kleene → Prop) :=
  fun _ _ => ⟨[.T, .U, .F], fun x _ _ => by cases x <;> decide⟩

end endorelation.kleene.ne
