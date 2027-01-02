import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Interval
import Odbas
import Odbas.Between
import Odbas.Moves

/-! (ℤ, >) -/

namespace endorelation.int.gt
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem empty : ¬ Empty ((· > ·) : Int → Int → Prop) := fun h => absurd (h 1 0) (by decide)
theorem identity : ¬ Identity ((· > ·) : Int → Int → Prop) := fun h => absurd (h 0 0) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem reflexive : ¬ Endorelation.Reflexive ((· > ·) : Int → Int → Prop) := by grind
theorem anti_reflexive : AntiReflexive ((· > ·) : Int → Int → Prop) := by intros; grind
theorem coreflexive : ¬ Coreflexive ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem anti_coreflexive : AntiCoreflexive ((· > ·) : Int → Int → Prop) := by intros; grind
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem symmetric : ¬ Endorelation.Symmetric ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem asymmetric : Endorelation.Asymmetric ((· > ·) : Int → Int → Prop) := by intros; grind
theorem anti_symmetric : AntiSymmetric ((· > ·) : Int → Int → Prop) := by intros; grind
theorem anti_asymmetric : AntiAsymmetric ((· > ·) : Int → Int → Prop) := by intros; grind
theorem transitive : Endorelation.Transitive ((· > ·) : Int → Int → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 2 1 0) (by decide)
theorem cotransitive : Cotransitive ((· > ·) : Int → Int → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· > ·) : Int → Int → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· > ·) : Int → Int → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0 2) (by decide)
theorem right_unique : ¬ RightUnique ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0 0) (by decide)
theorem complete : Complete ((· > ·) : Int → Int → Prop) := by intros; grind
theorem comparable : ¬ Comparable ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem incomparable : ¬ Incomparable ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem trichotomous : Trichotomous ((· > ·) : Int → Int → Prop) := by intros; grind

theorem left_total : LeftTotal ((· > ·) : Int → Int → Prop) := fun a => ⟨a - 1, by omega⟩

theorem right_total : RightTotal ((· > ·) : Int → Int → Prop) := fun a => ⟨a + 1, by omega⟩

theorem dense : ¬ Endorelation.Dense ((· > ·) : Int → Int → Prop) :=
  fun h => have ⟨x, h₀, h₁⟩ := h 1 0 (by decide); by omega

theorem downward_directed : DownwardDirected ((· > ·) : Int → Int → Prop) :=
  fun a b => ⟨max a b + 1, by omega, by omega⟩

theorem has_least : ¬ HasLeast ((· > ·) : Int → Int → Prop) := fun ⟨m, h⟩ => by have := h m; omega

theorem has_greatest : ¬ HasGreatest ((· > ·) : Int → Int → Prop) :=
  fun ⟨m, h⟩ => by have := h m; omega

theorem well_founded : ¬ Endorelation.WellFounded ((· > ·) : Int → Int → Prop) := fun h => by
  have ⟨m, _, hm⟩ := h (fun _ => True) ⟨0, trivial⟩
  exact hm (m + 1) trivial (by omega)
theorem ferrers : Ferrers ((· > ·) : Int → Int → Prop) := by intros; grind
theorem semitransitive : Semitransitive ((· > ·) : Int → Int → Prop) := by intros; grind

theorem difunctional : ¬ Endorelation.Difunctional ((· > ·) : Int → Int → Prop) :=
  fun h => absurd (h 1 0 3 2) (by decide)

theorem upward_directed : Endorelation.UpwardDirected ((· > ·) : Int → Int → Prop) :=
  fun a b => ⟨-(a.natAbs + b.natAbs + 1), by omega, by omega⟩

theorem set_like : Endorelation.SetLike ((· > ·) : Int → Int → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: has-increasing-pair, subsets-have-least

theorem locally_finite : Endorelation.LocallyFinite ((· > ·) : Int → Int → Prop) :=
  Between.gt

theorem homogeneous : Endorelation.Homogeneous ((· > ·) : Int → Int → Prop) :=
  (Moves.even_group (S := ℤ)).gt

end endorelation.int.gt
