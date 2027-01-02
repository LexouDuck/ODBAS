import Odbas
import Odbas.Between
import Odbas.Sizes

/-! (ℕ, ≠) -/

namespace endorelation.nat.ne
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem empty : ¬ Empty ((· ≠ ·) : Nat → Nat → Prop) := fun h => absurd (h 0 1) (by decide)
theorem identity : ¬ Identity ((· ≠ ·) : Nat → Nat → Prop) := by grind
theorem anti_identity : AntiIdentity ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem reflexive : ¬ Endorelation.Reflexive ((· ≠ ·) : Nat → Nat → Prop) := by grind
theorem anti_reflexive : AntiReflexive ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem coreflexive : ¬ Coreflexive ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_coreflexive : AntiCoreflexive ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem symmetric : Endorelation.Symmetric ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_symmetric : ¬ AntiSymmetric ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_asymmetric : AntiAsymmetric ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem transitive : ¬ Endorelation.Transitive ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem anti_transitive : ¬ AntiTransitive ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem cotransitive : Cotransitive ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≠ ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem right_unique : ¬ RightUnique ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem complete : Complete ((· ≠ ·) : Nat → Nat → Prop) := by intros; grind
theorem comparable : ¬ Comparable ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem incomparable : ¬ Incomparable ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem trichotomous : ¬ Trichotomous ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem has_least : ¬ HasLeast ((· ≠ ·) : Nat → Nat → Prop) := by grind
theorem has_greatest : ¬ HasGreatest ((· ≠ ·) : Nat → Nat → Prop) := by grind
theorem ferrers : ¬ Ferrers ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1 0) (by decide)
theorem semitransitive : ¬ Semitransitive ((· ≠ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 0 0) (by decide)

theorem left_total : Endorelation.LeftTotal ((· ≠ ·) : Nat → Nat → Prop) :=
  fun a => ⟨a + 1, by omega⟩

theorem right_total : Endorelation.RightTotal ((· ≠ ·) : Nat → Nat → Prop) :=
  fun a => ⟨a + 1, by omega⟩

theorem downward_directed : Endorelation.DownwardDirected ((· ≠ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨a + b + 1, by omega, by omega⟩

theorem upward_directed : Endorelation.UpwardDirected ((· ≠ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨a + b + 1, by omega, by omega⟩

theorem dense : Endorelation.Dense ((· ≠ ·) : Nat → Nat → Prop) :=
  fun a b _ => ⟨a + b + 1, by omega, by omega⟩

theorem set_like : Endorelation.SetLike ((· ≠ ·) : Nat → Nat → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, left-total, right-total, downward-directed, dense, has-increasing-pair, subsets-have-least

theorem locally_finite : ¬ Endorelation.LocallyFinite ((· ≠ ·) : Nat → Nat → Prop) :=
  Between.ne

end endorelation.nat.ne
