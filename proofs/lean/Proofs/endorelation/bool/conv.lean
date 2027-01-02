import Odbas

/-! (𝔹, ⇐) -/

namespace endorelation.bool.conv
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal (Odbas.rel Odbas.Bool.conv) := by decide
theorem empty : ¬ Empty (Odbas.rel Odbas.Bool.conv) := by decide
theorem identity : ¬ Identity (Odbas.rel Odbas.Bool.conv) := by decide
theorem anti_identity : ¬ AntiIdentity (Odbas.rel Odbas.Bool.conv) := by decide
theorem reflexive : Reflexive (Odbas.rel Odbas.Bool.conv) := by decide
theorem anti_reflexive : ¬ AntiReflexive (Odbas.rel Odbas.Bool.conv) := by decide
theorem coreflexive : ¬ Coreflexive (Odbas.rel Odbas.Bool.conv) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive (Odbas.rel Odbas.Bool.conv) := by decide
theorem left_quasi_reflexive : LeftQuasiReflexive (Odbas.rel Odbas.Bool.conv) := by decide
theorem right_quasi_reflexive : RightQuasiReflexive (Odbas.rel Odbas.Bool.conv) := by decide
theorem symmetric : ¬ Symmetric (Odbas.rel Odbas.Bool.conv) := by decide
theorem asymmetric : ¬ Asymmetric (Odbas.rel Odbas.Bool.conv) := by decide
theorem anti_symmetric : AntiSymmetric (Odbas.rel Odbas.Bool.conv) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric (Odbas.rel Odbas.Bool.conv) := by decide
theorem transitive : Transitive (Odbas.rel Odbas.Bool.conv) := by decide
theorem anti_transitive : ¬ AntiTransitive (Odbas.rel Odbas.Bool.conv) := by decide
theorem cotransitive : Cotransitive (Odbas.rel Odbas.Bool.conv) := by decide
theorem quasi_transitive : QuasiTransitive (Odbas.rel Odbas.Bool.conv) := by decide
theorem transitivity_of_incomparability : TransitivityOfIncomparability (Odbas.rel Odbas.Bool.conv) :=
  by decide
theorem left_total : LeftTotal (Odbas.rel Odbas.Bool.conv) := by decide
theorem right_total : RightTotal (Odbas.rel Odbas.Bool.conv) := by decide
theorem left_unique : ¬ LeftUnique (Odbas.rel Odbas.Bool.conv) := by decide
theorem right_unique : ¬ RightUnique (Odbas.rel Odbas.Bool.conv) := by decide
theorem left_euclidean : ¬ LeftEuclidean (Odbas.rel Odbas.Bool.conv) := by decide
theorem right_euclidean : ¬ RightEuclidean (Odbas.rel Odbas.Bool.conv) := by decide
theorem downward_directed : DownwardDirected (Odbas.rel Odbas.Bool.conv) := by decide
theorem dense : Dense (Odbas.rel Odbas.Bool.conv) := by decide
theorem complete : Complete (Odbas.rel Odbas.Bool.conv) := by decide
theorem comparable : Comparable (Odbas.rel Odbas.Bool.conv) := by decide
theorem incomparable : ¬ Incomparable (Odbas.rel Odbas.Bool.conv) := by decide
theorem trichotomous : ¬ Trichotomous (Odbas.rel Odbas.Bool.conv) := by decide
theorem has_least : HasLeast (Odbas.rel Odbas.Bool.conv) := by decide
theorem has_greatest : HasGreatest (Odbas.rel Odbas.Bool.conv) := by decide
theorem subsets_have_least : SubsetsHaveLeast (Odbas.rel Odbas.Bool.conv) := by intros; grind
theorem ferrers : Ferrers (Odbas.rel Odbas.Bool.conv) := by decide
theorem semitransitive : Semitransitive (Odbas.rel Odbas.Bool.conv) := by decide
theorem difunctional : ¬ Difunctional (Odbas.rel Odbas.Bool.conv) := by decide
theorem upward_directed : UpwardDirected (Odbas.rel Odbas.Bool.conv) := by decide

theorem has_increasing_pair : Endorelation.HasIncreasingPair (Odbas.rel Odbas.Bool.conv) :=
  fun x => by
  -- two of the first three are the same
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> first
    | exact ⟨0, 1, by decide, by rw [h0, h1]; decide⟩
    | exact ⟨0, 2, by decide, by rw [h0, h2]; decide⟩
    | exact ⟨1, 2, by decide, by rw [h1, h2]; decide⟩

theorem set_like : Endorelation.SetLike (Odbas.rel Odbas.Bool.conv) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, has-increasing-pair

theorem locally_finite : Endorelation.LocallyFinite (Odbas.rel Odbas.Bool.conv) :=
  fun _ _ => ⟨[false, true], fun x _ _ => by cases x <;> decide⟩

end endorelation.bool.conv
