import Mathlib.Order.Interval.Finset.Nat
import Odbas
import Odbas.Between

/-! (ℕ, ≤) -/

namespace endorelation.nat.le
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem empty : ¬ Empty ((· ≤ ·) : Nat → Nat → Prop) := fun h => absurd (h 0 0) (by decide)
theorem identity : ¬ Identity ((· ≤ ·) : Nat → Nat → Prop) := fun h => absurd (h 0 1) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem reflexive : Endorelation.Reflexive ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_reflexive : ¬ AntiReflexive ((· ≤ ·) : Nat → Nat → Prop) := by grind
theorem coreflexive : ¬ Coreflexive ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_coreflexive : ¬ AntiCoreflexive ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem left_quasi_reflexive : LeftQuasiReflexive ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem right_quasi_reflexive : RightQuasiReflexive ((· ≤ ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem symmetric : ¬ Endorelation.Symmetric ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_symmetric : AntiSymmetric ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_asymmetric : ¬ AntiAsymmetric ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem transitive : Endorelation.Transitive ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 0) (by decide)
theorem cotransitive : Cotransitive ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≤ ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem right_unique : ¬ RightUnique ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 1 0) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem complete : Complete ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem comparable : Comparable ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem incomparable : ¬ Incomparable ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem trichotomous : ¬ Trichotomous ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem has_least : HasLeast ((· ≤ ·) : Nat → Nat → Prop) := ⟨0, Nat.zero_le⟩

theorem has_greatest : ¬ HasGreatest ((· ≤ ·) : Nat → Nat → Prop) :=
  fun ⟨m, h⟩ => Nat.not_succ_le_self m (h (m + 1))

theorem downward_directed : DownwardDirected ((· ≤ ·) : Nat → Nat → Prop) :=
  fun a b => ⟨0, Nat.zero_le a, Nat.zero_le b⟩

theorem subsets_have_least : SubsetsHaveLeast ((· ≤ ·) : Nat → Nat → Prop) := by
  intro Z ⟨x, hx⟩
  -- Otherwise, by strong induction, no number is in Z.
  refine Classical.byContradiction fun none => ?_
  have empty : ∀ n, ¬ Z n := fun n => n.strongRecOn fun n ih hn =>
    none ⟨n, hn, fun k hk => Nat.le_of_not_lt fun lt => ih k lt hk⟩
  exact empty x hx

theorem has_increasing_pair : HasIncreasingPair ((· ≤ ·) : Nat → Nat → Prop) := by
  intro x
  have ⟨_, ⟨i, hi⟩, least⟩ := subsets_have_least (fun n => ∃ i, x i = n) ⟨x 0, 0, rfl⟩
  exact ⟨i, i + 1, Nat.lt_succ_self i, by rw [hi]; exact least _ ⟨i + 1, rfl⟩⟩
theorem ferrers : Ferrers ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem semitransitive : Semitransitive ((· ≤ ·) : Nat → Nat → Prop) := by intros; grind
theorem difunctional : ¬ Difunctional ((· ≤ ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 1 0 0) (by decide)

theorem set_like : Endorelation.SetLike ((· ≤ ·) : Nat → Nat → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, left-total, right-total, dense

theorem locally_finite : Endorelation.LocallyFinite ((· ≤ ·) : Nat → Nat → Prop) :=
  Between.le

end endorelation.nat.le
