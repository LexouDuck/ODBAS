import Odbas

/-! (𝔹, =) -/

namespace endorelation.bool.eq
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· = ·) : Bool → Bool → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· = ·) : Bool → Bool → Prop) := by decide
theorem identity : Identity ((· = ·) : Bool → Bool → Prop) := by decide
theorem anti_identity : ¬ AntiIdentity ((· = ·) : Bool → Bool → Prop) := by decide
theorem reflexive : Reflexive ((· = ·) : Bool → Bool → Prop) := by decide
theorem anti_reflexive : ¬ AntiReflexive ((· = ·) : Bool → Bool → Prop) := by decide
theorem coreflexive : Coreflexive ((· = ·) : Bool → Bool → Prop) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive ((· = ·) : Bool → Bool → Prop) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive ((· = ·) : Bool → Bool → Prop) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive ((· = ·) : Bool → Bool → Prop) := by decide
theorem symmetric : Symmetric ((· = ·) : Bool → Bool → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· = ·) : Bool → Bool → Prop) := by decide
theorem anti_symmetric : AntiSymmetric ((· = ·) : Bool → Bool → Prop) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric ((· = ·) : Bool → Bool → Prop) := by decide
theorem transitive : Transitive ((· = ·) : Bool → Bool → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· = ·) : Bool → Bool → Prop) := by decide
theorem cotransitive : ¬ Cotransitive ((· = ·) : Bool → Bool → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· = ·) : Bool → Bool → Prop) := by decide
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability ((· = ·) : Bool → Bool → Prop) :=
  by decide
theorem left_total : LeftTotal ((· = ·) : Bool → Bool → Prop) := by decide
theorem right_total : RightTotal ((· = ·) : Bool → Bool → Prop) := by decide
theorem left_unique : LeftUnique ((· = ·) : Bool → Bool → Prop) := by decide
theorem right_unique : RightUnique ((· = ·) : Bool → Bool → Prop) := by decide
theorem left_euclidean : LeftEuclidean ((· = ·) : Bool → Bool → Prop) := by decide
theorem right_euclidean : RightEuclidean ((· = ·) : Bool → Bool → Prop) := by decide
theorem difunctional : Difunctional ((· = ·) : Bool → Bool → Prop) := by decide
theorem downward_directed : ¬ DownwardDirected ((· = ·) : Bool → Bool → Prop) := by decide
theorem upward_directed : ¬ UpwardDirected ((· = ·) : Bool → Bool → Prop) := by decide
theorem dense : Dense ((· = ·) : Bool → Bool → Prop) := by decide
theorem complete : ¬ Complete ((· = ·) : Bool → Bool → Prop) := by decide
theorem comparable : ¬ Comparable ((· = ·) : Bool → Bool → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· = ·) : Bool → Bool → Prop) := by decide
theorem trichotomous : ¬ Trichotomous ((· = ·) : Bool → Bool → Prop) := by decide
theorem ferrers : ¬ Ferrers ((· = ·) : Bool → Bool → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· = ·) : Bool → Bool → Prop) := by decide
theorem has_least : ¬ HasLeast ((· = ·) : Bool → Bool → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· = ·) : Bool → Bool → Prop) := by decide

theorem has_increasing_pair : Endorelation.HasIncreasingPair ((· = ·) : Bool → Bool → Prop) :=
  Endorelation.hasIncreasingPair_of_all [true, false] (by decide) fun _ => rfl

theorem set_like : Endorelation.SetLike ((· = ·) : Bool → Bool → Prop) := Endorelation.setLike _

end endorelation.bool.eq
