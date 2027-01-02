import Odbas

/-! (N₅, ≠) -/

namespace endorelation.n5.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem identity : ¬ Identity ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem anti_identity : AntiIdentity ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem reflexive : ¬ Reflexive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem symmetric : Symmetric ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem transitive : ¬ Transitive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem cotransitive : Cotransitive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem left_total : LeftTotal ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem right_total : RightTotal ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem difunctional : ¬ Difunctional ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem downward_directed : DownwardDirected ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem upward_directed : UpwardDirected ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem dense : Dense ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem complete : Complete ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem comparable : ¬ Comparable ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide
theorem has_least : ¬ HasLeast ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  by decide

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  fun h => by obtain ⟨_, _, _, e⟩ := h fun _ => .«0»; exact e rfl

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) := Endorelation.setLike _

theorem locally_finite :
    Endorelation.LocallyFinite ((· ≠ ·) : Odbas.Pentagon → Odbas.Pentagon → Prop) :=
  fun _ _ => ⟨[.«0», .a, .b, .c, .«1»], fun x _ _ => by cases x <;> decide⟩

end endorelation.n5.ne
