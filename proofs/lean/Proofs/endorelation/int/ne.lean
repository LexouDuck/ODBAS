import Odbas

/-! (ℤ, ≠) -/

namespace endorelation.int.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem empty : ¬ Empty ((· ≠ ·) : Int → Int → Prop) := fun h => absurd (h 0 1) (by decide)
theorem identity : ¬ Identity ((· ≠ ·) : Int → Int → Prop) := by grind
theorem anti_identity : AntiIdentity ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem reflexive : ¬ Reflexive ((· ≠ ·) : Int → Int → Prop) := by grind
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem symmetric : Symmetric ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem asymmetric : ¬ Asymmetric ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem transitive : ¬ Transitive ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem cotransitive : Cotransitive ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Int → Int → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem complete : Complete ((· ≠ ·) : Int → Int → Prop) := by intros; grind
theorem comparable : ¬ Comparable ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem has_least : ¬ HasLeast ((· ≠ ·) : Int → Int → Prop) := by grind
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Int → Int → Prop) := by grind
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 1 0) (by decide)
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 0 0) (by decide)

-- Not proved here, though the rules may settle it: well-founded, left-total, right-total, downward-directed, dense, has-increasing-pair, subsets-have-least

end endorelation.int.ne
