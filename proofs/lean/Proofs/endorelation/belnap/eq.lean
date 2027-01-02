import Odbas

/-! (B₄, =) -/

namespace endorelation.belnap.eq
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem empty : ¬ Endorelation.Empty ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem identity : Identity ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem anti_identity : ¬ AntiIdentity ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem reflexive : Reflexive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem anti_reflexive : ¬ AntiReflexive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem coreflexive : Coreflexive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem anti_coreflexive : ¬ AntiCoreflexive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem left_quasi_reflexive : LeftQuasiReflexive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem right_quasi_reflexive : RightQuasiReflexive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem symmetric : Symmetric ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem asymmetric : ¬ Asymmetric ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem anti_symmetric : AntiSymmetric ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem anti_asymmetric : ¬ AntiAsymmetric ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem transitive : Transitive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem anti_transitive : ¬ AntiTransitive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem circular : Circular ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem cotransitive : ¬ Cotransitive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem quasi_transitive : QuasiTransitive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem left_total : LeftTotal ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem right_total : RightTotal ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem left_unique : LeftUnique ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem right_unique : RightUnique ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem left_euclidean : LeftEuclidean ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem right_euclidean : RightEuclidean ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem difunctional : Difunctional ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem downward_directed : ¬ DownwardDirected ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem upward_directed : ¬ UpwardDirected ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem dense : Dense ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem complete : ¬ Complete ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem comparable : ¬ Comparable ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem incomparable : ¬ Incomparable ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem trichotomous : ¬ Trichotomous ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem ferrers : ¬ Ferrers ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem semitransitive : ¬ Semitransitive ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  by decide
theorem has_least : ¬ HasLeast ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem has_greatest : ¬ HasGreatest ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem has_joins : ¬ HasJoins ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide
theorem has_meets : ¬ HasMeets ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) := by decide

theorem set_like : Endorelation.SetLike ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  Endorelation.setLike _

theorem has_increasing_pair :
    Endorelation.HasIncreasingPair ((· = ·) : Odbas.Belnap → Odbas.Belnap → Prop) :=
  Endorelation.hasIncreasingPair_of_all [.T, .B, .N, .F] (by decide) (by decide)

end endorelation.belnap.eq
