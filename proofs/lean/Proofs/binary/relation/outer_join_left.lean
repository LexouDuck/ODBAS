import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.PairLaws
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⟕) -/

namespace binary.relation.outer_join_left
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) := by
  rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem left_unital :
    ¬ Binary.LeftUnital (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨e, h, _⟩ => by
    have c : e.columns = ∅ := Finset.subset_empty.mp
      ((Finset.subset_union_left (s₁ := e.columns) (s₂ := ∅)).trans (congrArg columns (h (blank ∅))).le)
    -- a row of e would stay, next to an empty table
    have none : e.rows = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
      obtain ⟨u, hu, _⟩ := in_leftJoin (blank {0}) hr
      rw [h] at hu; exact Finset.notMem_empty _ hu
    have := mem_unit.mpr rfl; rw [← h unit] at this
    obtain ⟨r, hr, _⟩ := subset_leftJoin this
    rw [none] at hr; exact Finset.notMem_empty _ hr

theorem right_unital :
    ¬ Binary.RightUnital (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨_, _, h⟩ => absurd
    ((h (blank ∅) fun _ => leftJoin_absorb (Finset.empty_subset _)).trans
      (h unit fun _ => leftJoin_absorb (Finset.empty_subset _)).symm) (by decide)

theorem right_unital_not_unique :
    Binary.NotUnique.RightUnital (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, fun _ => leftJoin_absorb (Finset.empty_subset _)⟩

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_left (fun _ _ => Finset.subset_union_left)

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, _, only⟩ := h (table [0] [[0]])
    exact absurd ((only (table [0] [[0]]) (by decide)).trans (only (table [0] []) (by decide)).symm) (by decide)

theorem uniquely_regular_not_unique :
    Binary.NotUnique.UniquelyRegular (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a =>
  ⟨a, by simp only [leftJoin_self], by simp only [leftJoin_self]⟩

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem associative :
    ¬ Binary.Associative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [0] [[0]])) (by decide)

theorem flexible :
    Binary.Flexible (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b =>
    (leftJoin_back a b).trans (leftJoin_leftJoin a b).symm

theorem commutative :
    ¬ Binary.Commutative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] [[]])) (by decide)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftAbsorbant_of_right (fun _ _ => Finset.subset_union_right)

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightAbsorbant_of_left (fun _ _ => Finset.subset_union_left)

theorem idempotent :
    Binary.Idempotent (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  leftJoin_self

theorem conservative :
    ¬ Binary.Conservative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [[0]])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] [[]])) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [0] [[0]])) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem moufang :
    ¬ Binary.Moufang (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] [[]]) (table [] []) (table [0] [[0]])) (by decide)

theorem left_alternative :
    Binary.LeftAlternative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [leftJoin_self, leftJoin_same]

theorem right_alternative :
    Binary.RightAlternative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [leftJoin_self, leftJoin_twice]

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [0] [[0]])) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem medial :
    ¬ Binary.Medial (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem jordan_identity :
    Binary.JordanIdentity (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [leftJoin_self, leftJoin_back, leftJoin_leftJoin]

theorem central :
    ¬ Binary.Central (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftDivisible_of_right (fun _ _ => Finset.subset_union_right)

theorem right_divisible :
    ¬ Binary.RightDivisible (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightDivisible_of_left (fun _ _ => Finset.subset_union_left)

theorem diassociative :
    Binary.Diassociative (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  PairLaws.first_two leftJoin_self leftJoin_same leftJoin_leftJoin leftJoin_back leftJoin_twice fun a b =>
    leftJoin_absorb (Finset.union_comm b.columns a.columns).subset

theorem left_regular :
    Binary.LeftRegular (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  leftJoin_back

theorem rigid : ¬ Binary.Rigid (Odbas.Table.leftJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total TableSymmetries.turn_leftJoin

end binary.relation.outer_join_left
