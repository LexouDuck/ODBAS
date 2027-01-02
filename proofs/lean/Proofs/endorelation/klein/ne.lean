import Odbas

/-! (V₄, ≠) -/

namespace endorelation.klein.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem identity : ¬ Identity ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem anti_identity : AntiIdentity ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem reflexive : ¬ Reflexive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem symmetric : Symmetric ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem transitive : ¬ Transitive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem cotransitive : Cotransitive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem left_total : LeftTotal ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem right_total : RightTotal ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem difunctional : ¬ Difunctional ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem downward_directed : DownwardDirected ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem upward_directed : UpwardDirected ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem dense : Dense ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem complete : Complete ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem comparable : ¬ Comparable ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  by decide
theorem has_least : ¬ HasLeast ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  fun h => by obtain ⟨_, _, _, e⟩ := h fun _ => .e; exact e rfl

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) := Endorelation.setLike _

theorem locally_finite : Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Klein → Odbas.Klein → Prop) :=
  fun _ _ => ⟨[.e, .a, .b, .c], fun x _ _ => by cases x <;> decide⟩

end endorelation.klein.ne
