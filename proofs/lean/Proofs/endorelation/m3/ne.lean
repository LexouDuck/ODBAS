import Odbas

/-! (M₃, ≠) -/

namespace endorelation.m3.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem identity : ¬ Identity ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem anti_identity : AntiIdentity ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem reflexive : ¬ Reflexive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem symmetric : Symmetric ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem transitive : ¬ Transitive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem cotransitive : Cotransitive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem left_total : LeftTotal ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem right_total : RightTotal ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem difunctional : ¬ Difunctional ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem downward_directed : DownwardDirected ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem upward_directed : UpwardDirected ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem dense : Dense ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem complete : Complete ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem comparable : ¬ Comparable ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  by decide
theorem has_least : ¬ HasLeast ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  fun h => by obtain ⟨_, _, _, e⟩ := h fun _ => .«0»; exact e rfl

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) := Endorelation.setLike _

theorem locally_finite : Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Diamond → Odbas.Diamond → Prop) :=
  fun _ _ => ⟨[.«0», .a, .b, .c, .«1»], fun x _ _ => by cases x <;> decide⟩

end endorelation.m3.ne
