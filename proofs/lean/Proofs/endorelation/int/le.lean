import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Odbas
import Odbas.Between
import Odbas.Complete
import Odbas.Moves

/-! (ℤ, ≤) -/

namespace endorelation.int.le
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem empty : ¬ Empty ((· ≤ ·) : Int → Int → Prop) := fun h => absurd (h 0 0) (by decide)
theorem identity : ¬ Identity ((· ≤ ·) : Int → Int → Prop) := fun h => absurd (h 0 1) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem reflexive : Endorelation.Reflexive ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem anti_reflexive : ¬ AntiReflexive ((· ≤ ·) : Int → Int → Prop) := by grind
theorem coreflexive : ¬ Coreflexive ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_coreflexive : ¬ AntiCoreflexive ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem left_quasi_reflexive : LeftQuasiReflexive ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem right_quasi_reflexive : RightQuasiReflexive ((· ≤ ·) : Int → Int → Prop) :=
  by intros; grind
theorem symmetric : ¬ Endorelation.Symmetric ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem asymmetric : ¬ Endorelation.Asymmetric ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem anti_symmetric : AntiSymmetric ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem anti_asymmetric : ¬ AntiAsymmetric ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem transitive : Endorelation.Transitive ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 0) (by decide)
theorem cotransitive : Cotransitive ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· ≤ ·) : Int → Int → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem right_unique : ¬ RightUnique ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0 1) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 1 0) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 0) (by decide)
theorem complete : Complete ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem comparable : Comparable ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem incomparable : ¬ Incomparable ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem trichotomous : ¬ Trichotomous ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem has_least : ¬ HasLeast ((· ≤ ·) : Int → Int → Prop) :=
  fun ⟨m, h⟩ => by have := h (m - 1); omega

theorem has_greatest : ¬ HasGreatest ((· ≤ ·) : Int → Int → Prop) :=
  fun ⟨m, h⟩ => by have := h (m + 1); omega

theorem downward_directed : DownwardDirected ((· ≤ ·) : Int → Int → Prop) :=
  fun a b => ⟨min a b, by omega, by omega⟩

theorem subsets_have_least : ¬ SubsetsHaveLeast ((· ≤ ·) : Int → Int → Prop) := fun h => by
  have ⟨m, _, hm⟩ := h (fun _ => True) ⟨0, trivial⟩
  have := hm (m - 1) trivial
  omega
theorem ferrers : Ferrers ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem semitransitive : Semitransitive ((· ≤ ·) : Int → Int → Prop) := by intros; grind
theorem difunctional : ¬ Difunctional ((· ≤ ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 1 0 0) (by decide)

theorem has_increasing_pair : ¬ Endorelation.HasIncreasingPair ((· ≤ ·) : Int → Int → Prop) :=
  fun h => by
  obtain ⟨i, j, l, e⟩ := h fun n => -(n : Int)
  have : -(i : Int) ≤ -(j : Int) := e
  omega

theorem set_like : Endorelation.SetLike ((· ≤ ·) : Int → Int → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: well-founded, left-total, right-total, dense, has-increasing-pair

theorem locally_finite : Endorelation.LocallyFinite ((· ≤ ·) : Int → Int → Prop) :=
  Between.le

theorem homogeneous : Endorelation.Homogeneous ((· ≤ ·) : Int → Int → Prop) :=
  (Moves.even_group (S := ℤ)).le

theorem dedekind_complete : Endorelation.DedekindComplete ((· ≤ ·) : Int → Int → Prop) :=
  Complete.le

end endorelation.int.le
