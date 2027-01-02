import Odbas

/-! (RPS, ≠) -/

namespace endorelation.rps.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem identity : ¬ Identity ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem anti_identity : AntiIdentity ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem reflexive : ¬ Reflexive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) :=
  by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) :=
  by decide
theorem symmetric : Symmetric ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem transitive : ¬ Transitive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem cotransitive : Cotransitive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) :=
  by decide
theorem left_total : LeftTotal ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem right_total : RightTotal ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem difunctional : ¬ Difunctional ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem downward_directed : DownwardDirected ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) :=
  by decide
theorem upward_directed : UpwardDirected ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem dense : Dense ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem complete : Complete ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem comparable : ¬ Comparable ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem has_least : ¬ HasLeast ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) :=
  fun h => by obtain ⟨_, _, _, e⟩ := h fun _ => .rock; exact e rfl

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) := Endorelation.setLike _

theorem locally_finite : Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Hand → Odbas.Hand → Prop) :=
  fun _ _ => ⟨[.rock, .paper, .scissors], fun x _ _ => by cases x <;> decide⟩

end endorelation.rps.ne
