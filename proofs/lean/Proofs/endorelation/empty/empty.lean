import Odbas

/-! (∅, ∅) -/

namespace endorelation.empty.empty
open Odbas Odbas.Endorelation

theorem universal : Universal Odbas.Empty.rel := by decide
theorem empty : Empty Odbas.Empty.rel := by decide
theorem identity : Identity Odbas.Empty.rel := by decide
theorem anti_identity : AntiIdentity Odbas.Empty.rel := by decide
theorem reflexive : Reflexive Odbas.Empty.rel := by decide
theorem anti_reflexive : AntiReflexive Odbas.Empty.rel := by decide
theorem coreflexive : Coreflexive Odbas.Empty.rel := by decide
theorem anti_coreflexive : AntiCoreflexive Odbas.Empty.rel := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive Odbas.Empty.rel := by decide
theorem right_quasi_reflexive : RightQuasiReflexive Odbas.Empty.rel := by decide
theorem symmetric : Symmetric Odbas.Empty.rel := by decide
theorem asymmetric : Asymmetric Odbas.Empty.rel := by decide
theorem anti_symmetric : AntiSymmetric Odbas.Empty.rel := by decide
theorem anti_asymmetric : AntiAsymmetric Odbas.Empty.rel := by decide
theorem transitive : Transitive Odbas.Empty.rel := by decide
theorem anti_transitive : AntiTransitive Odbas.Empty.rel := by decide
theorem cotransitive : Cotransitive Odbas.Empty.rel := by decide
theorem quasi_transitive : QuasiTransitive Odbas.Empty.rel := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability Odbas.Empty.rel :=
  by decide
theorem left_total : LeftTotal Odbas.Empty.rel := by decide
theorem right_total : RightTotal Odbas.Empty.rel := by decide
theorem left_unique : LeftUnique Odbas.Empty.rel := by decide
theorem right_unique : RightUnique Odbas.Empty.rel := by decide
theorem left_euclidean : LeftEuclidean Odbas.Empty.rel := by decide
theorem right_euclidean : RightEuclidean Odbas.Empty.rel := by decide
theorem downward_directed : DownwardDirected Odbas.Empty.rel := by decide
theorem dense : Dense Odbas.Empty.rel := by decide
theorem complete : Complete Odbas.Empty.rel := by decide
theorem comparable : Comparable Odbas.Empty.rel := by decide
theorem incomparable : Incomparable Odbas.Empty.rel := by decide
theorem trichotomous : Trichotomous Odbas.Empty.rel := by decide
theorem has_least : ¬ HasLeast Odbas.Empty.rel := by decide
theorem has_greatest : ¬ HasGreatest Odbas.Empty.rel := by decide
theorem subsets_have_least : SubsetsHaveLeast Odbas.Empty.rel := by intros; grind
theorem ferrers : Ferrers Odbas.Empty.rel := by decide
theorem semitransitive : Semitransitive Odbas.Empty.rel := by decide
theorem difunctional : Difunctional Odbas.Empty.rel := by decide
theorem upward_directed : UpwardDirected Odbas.Empty.rel := by decide
theorem well_founded : Endorelation.WellFounded Odbas.Empty.rel := by intros; grind

theorem has_increasing_pair : Endorelation.HasIncreasingPair Odbas.Empty.rel :=
  fun x => nomatch x 0

theorem set_like : Endorelation.SetLike Odbas.Empty.rel := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, has-increasing-pair

end endorelation.empty.empty
