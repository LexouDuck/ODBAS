import Odbas

/-! (∅, ≠) -/

namespace endorelation.empty.ne
open Odbas Odbas.Endorelation

theorem universal : Universal ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem empty : Endorelation.Empty ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem identity : Identity ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem anti_identity : AntiIdentity ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem reflexive : Reflexive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem coreflexive : Coreflexive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem symmetric : Symmetric ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem asymmetric : Asymmetric ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem anti_symmetric : AntiSymmetric ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem transitive : Transitive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem anti_transitive : AntiTransitive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem cotransitive : Cotransitive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Empty → Empty → Prop) :=
  by decide
theorem well_founded : Endorelation.WellFounded ((· ≠ ·) : Empty → Empty → Prop) :=
  by intros; grind
theorem left_total : LeftTotal ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem right_total : RightTotal ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem left_unique : LeftUnique ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem right_unique : RightUnique ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem left_euclidean : LeftEuclidean ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem right_euclidean : RightEuclidean ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem difunctional : Difunctional ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem downward_directed : DownwardDirected ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem upward_directed : UpwardDirected ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem dense : Dense ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem complete : Complete ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem comparable : Comparable ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem incomparable : Incomparable ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem trichotomous : Trichotomous ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem set_like : SetLike ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem ferrers : Ferrers ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem semitransitive : Semitransitive ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem has_least : ¬ HasLeast ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Empty → Empty → Prop) := by decide
theorem subsets_have_least : SubsetsHaveLeast ((· ≠ ·) : Empty → Empty → Prop) := by intros; grind

theorem has_increasing_pair : Endorelation.HasIncreasingPair ((· ≠ ·) : Empty → Empty → Prop) :=
  fun x => (x 0).elim

end endorelation.empty.ne
