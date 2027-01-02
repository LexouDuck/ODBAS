import Odbas

/-! (𝕋, ≠) -/

namespace endorelation.trit.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem identity : ¬ Identity ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem anti_identity : AntiIdentity ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem reflexive : ¬ Reflexive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) :=
  by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) :=
  by decide
theorem symmetric : Symmetric ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem transitive : ¬ Transitive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem cotransitive : Cotransitive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) :=
  by decide
theorem left_total : LeftTotal ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem right_total : RightTotal ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem difunctional : ¬ Difunctional ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem downward_directed : DownwardDirected ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) :=
  by decide
theorem upward_directed : UpwardDirected ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem dense : Dense ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem complete : Complete ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem comparable : ¬ Comparable ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem has_least : ¬ HasLeast ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) :=
  fun h => by obtain ⟨_, _, _, e⟩ := h fun _ => .«0»; exact e rfl

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) := Endorelation.setLike _

theorem locally_finite : Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Trit → Odbas.Trit → Prop) :=
  fun _ _ => ⟨[.«0», .«1», .«2»], fun x _ _ => by cases x <;> decide⟩

end endorelation.trit.ne
