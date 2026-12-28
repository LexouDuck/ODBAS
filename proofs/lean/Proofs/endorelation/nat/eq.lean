import Odbas

/-! (ℕ, =) -/

namespace endorelation.nat.eq
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem empty : ¬ Empty ((· = ·) : Nat → Nat → Prop) := fun h => absurd (h 0 0) (by decide)
theorem identity : Identity ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_identity : ¬ AntiIdentity ((· = ·) : Nat → Nat → Prop) := by grind
theorem reflexive : Reflexive ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_reflexive : ¬ AntiReflexive ((· = ·) : Nat → Nat → Prop) := by grind
theorem coreflexive : Coreflexive ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_coreflexive : ¬ AntiCoreflexive ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem left_quasi_reflexive : LeftQuasiReflexive ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem right_quasi_reflexive : RightQuasiReflexive ((· = ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem symmetric : Symmetric ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem asymmetric : ¬ Asymmetric ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_symmetric : AntiSymmetric ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_asymmetric : ¬ AntiAsymmetric ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem transitive : Transitive ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 0) (by decide)
theorem cotransitive : ¬ Cotransitive ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem quasi_transitive : QuasiTransitive ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem transitivity_of_incomparability : ¬ TransitivityOfIncomparability ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem left_total : LeftTotal ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem right_total : RightTotal ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem left_unique : LeftUnique ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem right_unique : RightUnique ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem left_euclidean : LeftEuclidean ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem right_euclidean : RightEuclidean ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem dense : Dense ((· = ·) : Nat → Nat → Prop) := by intros; grind
theorem complete : ¬ Complete ((· = ·) : Nat → Nat → Prop) := fun h => absurd (h 0 1) (by decide)
theorem comparable : ¬ Comparable ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem incomparable : ¬ Incomparable ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem trichotomous : ¬ Trichotomous ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem ferrers : ¬ Ferrers ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1 1) (by decide)
theorem semitransitive : ¬ Semitransitive ((· = ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 0 1) (by decide)

-- Not proved here, though the rules may settle it: well-founded, downward-directed, has-increasing-pair, has-least, has-greatest, subsets-have-least

end endorelation.nat.eq
