import Mathlib.Order.Interval.Finset.Nat
import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.RelationMoves

/-! (ℕ, ≥) -/

namespace endorelation.nat.ge
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem empty : ¬ Empty ((· ≥ ·) : Nat → Nat → Prop) := fun h => absurd (h 0) (by decide)
theorem identity : ¬ Identity ((· ≥ ·) : Nat → Nat → Prop) := fun h => absurd (h 1 0) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem reflexive : Endorelation.Reflexive ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_reflexive : ¬ AntiReflexive ((· ≥ ·) : Nat → Nat → Prop) := by grind
theorem coreflexive : ¬ Coreflexive ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1) (by decide)
theorem anti_coreflexive : ¬ AntiCoreflexive ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0) (by decide)
theorem left_quasi_reflexive : LeftQuasiReflexive ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem right_quasi_reflexive : RightQuasiReflexive ((· ≥ ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem symmetric : ¬ Endorelation.Symmetric ((· ≥ ·) : Nat → Nat → Prop) := fun h => absurd (h 1) (by decide)
theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0) (by decide)
theorem anti_symmetric : AntiSymmetric ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_asymmetric : ¬ AntiAsymmetric ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0) (by decide)
theorem transitive : Endorelation.Transitive ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 0) (by decide)
theorem cotransitive : Cotransitive ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≥ ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem right_unique : ¬ RightUnique ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 1) (by decide)
theorem complete : Complete ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem comparable : Comparable ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem incomparable : ¬ Incomparable ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem trichotomous : ¬ Trichotomous ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem has_least : ¬ HasLeast ((· ≥ ·) : Nat → Nat → Prop) :=
  fun ⟨m, h⟩ => Nat.not_succ_le_self m (h (m + 1))

theorem has_greatest : HasGreatest ((· ≥ ·) : Nat → Nat → Prop) := ⟨0, Nat.zero_le⟩

theorem downward_directed : DownwardDirected ((· ≥ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨max a b, Nat.le_max_left a b, Nat.le_max_right a b⟩

theorem subsets_have_least : ¬ SubsetsHaveLeast ((· ≥ ·) : Nat → Nat → Prop) := fun h => by
  have ⟨m, _, hm⟩ := h (fun _ => True) ⟨0, trivial⟩
  exact Nat.not_succ_le_self m (hm (m + 1) trivial)

theorem has_increasing_pair : ¬ HasIncreasingPair ((· ≥ ·) : Nat → Nat → Prop) := fun h => by
  have ⟨i, j, lt, ge⟩ := h id
  exact Nat.not_lt.mpr ge lt
theorem ferrers : Ferrers ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem semitransitive : Semitransitive ((· ≥ ·) : Nat → Nat → Prop) := by intros; grind
theorem difunctional : ¬ Difunctional ((· ≥ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1 1) (by decide)

theorem set_like : Endorelation.SetLike ((· ≥ ·) : Nat → Nat → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, left-total, right-total, dense

theorem locally_finite : Endorelation.LocallyFinite ((· ≥ ·) : Nat → Nat → Prop) :=
  Between.ge

theorem dedekind_complete : Endorelation.DedekindComplete ((· ≥ ·) : Nat → Nat → Prop) :=
  Complete.ge_of_least

theorem rigid : Endorelation.Rigid ((· ≥ ·) : Nat → Nat → Prop) :=
  fun f g ⟨p, q, r⟩ => Symmetries.well p q fun a b h => (r b a).mp h

end endorelation.nat.ge
