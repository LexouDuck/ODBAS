import Odbas

/-! ({∗}, =) -/

namespace endorelation.unit.eq
open Odbas Odbas.Endorelation

theorem universal : Universal ((· = ·) : Unit → Unit → Prop) := by decide
theorem empty : ¬ Empty ((· = ·) : Unit → Unit → Prop) := by decide
theorem identity : Identity ((· = ·) : Unit → Unit → Prop) := by decide
theorem anti_identity : ¬ AntiIdentity ((· = ·) : Unit → Unit → Prop) := by decide
theorem reflexive : Reflexive ((· = ·) : Unit → Unit → Prop) := by decide
theorem anti_reflexive : ¬ AntiReflexive ((· = ·) : Unit → Unit → Prop) := by decide
theorem coreflexive : Coreflexive ((· = ·) : Unit → Unit → Prop) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive ((· = ·) : Unit → Unit → Prop) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive ((· = ·) : Unit → Unit → Prop) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive ((· = ·) : Unit → Unit → Prop) := by decide
theorem symmetric : Symmetric ((· = ·) : Unit → Unit → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· = ·) : Unit → Unit → Prop) := by decide
theorem anti_symmetric : AntiSymmetric ((· = ·) : Unit → Unit → Prop) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric ((· = ·) : Unit → Unit → Prop) := by decide
theorem transitive : Transitive ((· = ·) : Unit → Unit → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· = ·) : Unit → Unit → Prop) := by decide
theorem cotransitive : Cotransitive ((· = ·) : Unit → Unit → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· = ·) : Unit → Unit → Prop) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· = ·) : Unit → Unit → Prop) :=
  by decide
theorem left_total : LeftTotal ((· = ·) : Unit → Unit → Prop) := by decide
theorem right_total : RightTotal ((· = ·) : Unit → Unit → Prop) := by decide
theorem left_unique : LeftUnique ((· = ·) : Unit → Unit → Prop) := by decide
theorem right_unique : RightUnique ((· = ·) : Unit → Unit → Prop) := by decide
theorem left_euclidean : LeftEuclidean ((· = ·) : Unit → Unit → Prop) := by decide
theorem right_euclidean : RightEuclidean ((· = ·) : Unit → Unit → Prop) := by decide
theorem downward_directed : DownwardDirected ((· = ·) : Unit → Unit → Prop) := by decide
theorem dense : Dense ((· = ·) : Unit → Unit → Prop) := by decide
theorem complete : Complete ((· = ·) : Unit → Unit → Prop) := by decide
theorem comparable : Comparable ((· = ·) : Unit → Unit → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· = ·) : Unit → Unit → Prop) := by decide
theorem trichotomous : ¬ Trichotomous ((· = ·) : Unit → Unit → Prop) := by decide
theorem has_least : HasLeast ((· = ·) : Unit → Unit → Prop) := by decide
theorem has_greatest : HasGreatest ((· = ·) : Unit → Unit → Prop) := by decide
theorem subsets_have_least : SubsetsHaveLeast ((· = ·) : Unit → Unit → Prop) := by intros; grind
theorem ferrers : Ferrers ((· = ·) : Unit → Unit → Prop) := by decide
theorem semitransitive : Semitransitive ((· = ·) : Unit → Unit → Prop) := by decide
theorem difunctional : Difunctional ((· = ·) : Unit → Unit → Prop) := by decide
theorem upward_directed : UpwardDirected ((· = ·) : Unit → Unit → Prop) := by decide

theorem has_increasing_pair : Endorelation.HasIncreasingPair ((· = ·) : Unit → Unit → Prop) :=
  fun _ => ⟨0, 1, by decide, rfl⟩

theorem set_like : Endorelation.SetLike ((· = ·) : Unit → Unit → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, has-increasing-pair

end endorelation.unit.eq
