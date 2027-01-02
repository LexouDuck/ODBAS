import Mathlib.Order.Interval.Finset.Nat
import Odbas
import Odbas.Between

/-! (ℕ, >) -/

namespace endorelation.nat.gt
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem empty : ¬ Empty ((· > ·) : Nat → Nat → Prop) := fun h => absurd (h 1) (by decide)
theorem identity : ¬ Identity ((· > ·) : Nat → Nat → Prop) := fun h => absurd (h 0 0) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem reflexive : ¬ Endorelation.Reflexive ((· > ·) : Nat → Nat → Prop) := by grind
theorem anti_reflexive : AntiReflexive ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem coreflexive : ¬ Coreflexive ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1) (by decide)
theorem anti_coreflexive : AntiCoreflexive ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1) (by decide)
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1) (by decide)
theorem symmetric : ¬ Endorelation.Symmetric ((· > ·) : Nat → Nat → Prop) := fun h => absurd (h 1) (by decide)
theorem asymmetric : Endorelation.Asymmetric ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_symmetric : AntiSymmetric ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_asymmetric : AntiAsymmetric ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem transitive : Endorelation.Transitive ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 2 1 0) (by decide)
theorem cotransitive : Cotransitive ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· > ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 2) (by decide)
theorem right_unique : ¬ RightUnique ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 2 0 1) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 0) (by decide)
theorem dense : ¬ Endorelation.Dense ((· > ·) : Nat → Nat → Prop) := fun h => absurd (h 1) (by decide)
theorem complete : Complete ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem comparable : ¬ Comparable ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem incomparable : ¬ Incomparable ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem trichotomous : Trichotomous ((· > ·) : Nat → Nat → Prop) := by intros; grind

theorem left_total : ¬ LeftTotal ((· > ·) : Nat → Nat → Prop) :=
  fun h => have ⟨x, hx⟩ := h 0; Nat.not_lt_zero x hx

theorem left_total_except : Endorelation.Except.LeftTotal ((· > ·) : Nat → Nat → Prop) 0 :=
  fun a h => ⟨0, Nat.pos_of_ne_zero h⟩

theorem right_total : RightTotal ((· > ·) : Nat → Nat → Prop) :=
  fun a => ⟨a + 1, Nat.lt_succ_self a⟩

theorem downward_directed : DownwardDirected ((· > ·) : Nat → Nat → Prop) :=
  fun a b => ⟨max a b + 1, by omega, by omega⟩

theorem has_least : ¬ HasLeast ((· > ·) : Nat → Nat → Prop) := fun ⟨m, h⟩ => Nat.lt_irrefl m (h m)

theorem has_greatest : ¬ HasGreatest ((· > ·) : Nat → Nat → Prop) :=
  fun ⟨m, h⟩ => Nat.lt_irrefl m (h m)

theorem has_greatest_except : Endorelation.Except.HasGreatest ((· > ·) : Nat → Nat → Prop) 0 :=
  ⟨0, fun a h => Nat.pos_of_ne_zero h⟩

theorem well_founded : ¬ Endorelation.WellFounded ((· > ·) : Nat → Nat → Prop) := fun h => by
  have ⟨m, _, hm⟩ := h (fun _ => True) ⟨0, trivial⟩
  exact hm (m + 1) trivial (Nat.lt_succ_self m)
theorem ferrers : Ferrers ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem semitransitive : Semitransitive ((· > ·) : Nat → Nat → Prop) := by intros; grind
theorem upward_directed : ¬ UpwardDirected ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)

theorem upward_directed_except :
    Endorelation.Except.UpwardDirected ((· > ·) : Nat → Nat → Prop) 0 :=
  fun a b h k => ⟨0, Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero k⟩

theorem difunctional : ¬ Endorelation.Difunctional ((· > ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 3 2) (by decide)

theorem set_like : Endorelation.SetLike ((· > ·) : Nat → Nat → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: has-increasing-pair, subsets-have-least

theorem locally_finite : Endorelation.LocallyFinite ((· > ·) : Nat → Nat → Prop) :=
  Between.gt

theorem conversely_well_founded : Endorelation.ConverselyWellFounded ((· > ·) : Nat → Nat → Prop) :=
  fun Z ⟨x, h⟩ => by
    obtain ⟨m, k, l⟩ := (wellFounded_lt (α := ℕ)).has_min {a | Z a} ⟨x, h⟩
    exact ⟨m, k, fun n => l n⟩

end endorelation.nat.gt
