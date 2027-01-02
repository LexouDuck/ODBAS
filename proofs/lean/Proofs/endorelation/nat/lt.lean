import Mathlib.Order.Interval.Finset.Nat
import Odbas
import Odbas.Between

/-! (ℕ, <) -/

namespace endorelation.nat.lt
open Odbas Odbas.Endorelation

theorem universal : ¬ Universal ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem empty : ¬ Empty ((· < ·) : Nat → Nat → Prop) := fun h => absurd (h 0 1) (by decide)
theorem identity : ¬ Identity ((· < ·) : Nat → Nat → Prop) := fun h => absurd (h 0 0) (by decide)
theorem anti_identity : ¬ AntiIdentity ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0) (by decide)
theorem reflexive : ¬ Endorelation.Reflexive ((· < ·) : Nat → Nat → Prop) := by grind
theorem anti_reflexive : AntiReflexive ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem coreflexive : ¬ Coreflexive ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem anti_coreflexive : AntiCoreflexive ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem left_quasi_reflexive : ¬ LeftQuasiReflexive ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem right_quasi_reflexive : ¬ RightQuasiReflexive ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem symmetric : ¬ Endorelation.Symmetric ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem asymmetric : Endorelation.Asymmetric ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_symmetric : AntiSymmetric ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_asymmetric : AntiAsymmetric ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem transitive : Endorelation.Transitive ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem anti_transitive : ¬ AntiTransitive ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem cotransitive : Cotransitive ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem quasi_transitive : QuasiTransitive ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem transitivity_of_incomparability : TransitivityOfIncomparability ((· < ·) : Nat → Nat → Prop) :=
  by intros; grind
theorem left_unique : ¬ LeftUnique ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 2 1) (by decide)
theorem right_unique : ¬ RightUnique ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 2) (by decide)
theorem left_euclidean : ¬ LeftEuclidean ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 1 0 0) (by decide)
theorem right_euclidean : ¬ RightEuclidean ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1 1) (by decide)
theorem downward_directed : ¬ DownwardDirected ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem complete : Complete ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem comparable : ¬ Comparable ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 0) (by decide)
theorem incomparable : ¬ Incomparable ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 0 1) (by decide)
theorem trichotomous : Trichotomous ((· < ·) : Nat → Nat → Prop) := by intros; grind

theorem downward_directed_except :
    Endorelation.Except.DownwardDirected ((· < ·) : Nat → Nat → Prop) 0 :=
  fun a b h k => ⟨0, Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero k⟩

theorem left_total : LeftTotal ((· < ·) : Nat → Nat → Prop) :=
  fun a => ⟨a + 1, Nat.lt_succ_self a⟩

theorem right_total : ¬ RightTotal ((· < ·) : Nat → Nat → Prop) :=
  fun h => have ⟨x, hx⟩ := h 0; Nat.not_lt_zero x hx

theorem right_total_except : Endorelation.Except.RightTotal ((· < ·) : Nat → Nat → Prop) 0 :=
  fun a h => ⟨0, Nat.pos_of_ne_zero h⟩

theorem dense : ¬ Endorelation.Dense ((· < ·) : Nat → Nat → Prop) :=
  fun h => have ⟨x, h₀, h₁⟩ := h 0 1 (by decide); by omega

theorem has_least : ¬ HasLeast ((· < ·) : Nat → Nat → Prop) := fun ⟨m, h⟩ => Nat.lt_irrefl m (h m)

theorem has_least_except : Endorelation.Except.HasLeast ((· < ·) : Nat → Nat → Prop) 0 :=
  ⟨0, fun a h => Nat.pos_of_ne_zero h⟩

theorem has_greatest : ¬ HasGreatest ((· < ·) : Nat → Nat → Prop) :=
  fun ⟨m, h⟩ => Nat.lt_irrefl m (h m)

theorem well_founded : Endorelation.WellFounded ((· < ·) : Nat → Nat → Prop) := by
  intro Z ⟨x, hx⟩
  refine Classical.byContradiction fun none => ?_
  have empty : ∀ n, ¬ Z n := fun n => n.strongRecOn fun n ih hn =>
    none ⟨n, hn, fun k hk lt => ih k lt hk⟩
  exact empty x hx
theorem ferrers : Ferrers ((· < ·) : Nat → Nat → Prop) := by intros; grind
theorem semitransitive : Semitransitive ((· < ·) : Nat → Nat → Prop) := by intros; grind

theorem difunctional : ¬ Endorelation.Difunctional ((· < ·) : Nat → Nat → Prop) :=
  fun h => absurd (h 2 3 0 1) (by decide)

theorem upward_directed : Endorelation.UpwardDirected ((· < ·) : Nat → Nat → Prop) :=
  fun a b => ⟨a + b + 1, by omega, by omega⟩

theorem set_like : Endorelation.SetLike ((· < ·) : Nat → Nat → Prop) := Endorelation.setLike _

-- Not proved here, though the rules may settle it: has-increasing-pair, subsets-have-least

theorem locally_finite : Endorelation.LocallyFinite ((· < ·) : Nat → Nat → Prop) :=
  Between.lt

end endorelation.nat.lt
