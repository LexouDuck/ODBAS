import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.PairLaws
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⟖) -/

namespace binary.relation.outer_join_right
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  by
    rintro a b c d rfl rfl; rfl

theorem closed :
    Binary.Closed (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨_, _, h⟩ => absurd
    ((h (blank ∅) fun _ => leftJoin_absorb (Finset.empty_subset _)).trans
      (h unit fun _ => leftJoin_absorb (Finset.empty_subset _)).symm) (by decide)

theorem left_unital_not_unique :
    Binary.NotUnique.LeftUnital (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, fun _ => leftJoin_absorb (Finset.empty_subset _)⟩

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨e, h, _⟩ => by
    have c : e.columns = ∅ := Finset.subset_empty.mp
      ((Finset.subset_union_left (s₁ := e.columns) (s₂ := ∅)).trans (congrArg columns (h (blank ∅))).le)
    -- a row of e would stay, next to an empty table
    have none : e.rows = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
      obtain ⟨u, hu, _⟩ := in_leftJoin (blank {0}) hr
      rw [show leftJoin e _ = _ from h _] at hu; exact Finset.notMem_empty _ hu
    have := mem_unit.mpr rfl; rw [← h unit] at this
    obtain ⟨r, hr, _⟩ := subset_leftJoin this
    rw [none] at hr; exact Finset.notMem_empty _ hr

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_right (fun _ _ => Finset.subset_union_left)

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, _, only⟩ := h (table [0] [[0]])
    exact absurd ((only (table [0] [[0]]) (by decide)).trans (only (table [0] []) (by decide)).symm) (by decide)

theorem uniquely_regular_not_unique :
    Binary.NotUnique.UniquelyRegular (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a =>
  ⟨a, by simp only [leftJoin_self], by simp only [leftJoin_self]⟩

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem associative :
    ¬ Binary.Associative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [1] [[0]]) (table [0] [[0]])) (by decide)

theorem flexible :
    Binary.Flexible (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b =>
    (leftJoin_leftJoin a b).trans (leftJoin_back a b).symm

theorem commutative :
    ¬ Binary.Commutative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] [[]])) (by decide)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftAbsorbant_of_right (fun _ _ => Finset.subset_union_left)

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightAbsorbant_of_left (fun _ _ => Finset.subset_union_right)

theorem idempotent :
    Binary.Idempotent (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  leftJoin_self

theorem conservative :
    ¬ Binary.Conservative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [1] [])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [])) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [0] [[0]]) (table [] [[]])) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [] [])) (by decide)

theorem moufang :
    ¬ Binary.Moufang (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [[0]]) (table [] [[]])) (by decide)

theorem left_alternative :
    Binary.LeftAlternative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [leftJoin_self, leftJoin_twice]

theorem right_alternative :
    Binary.RightAlternative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [leftJoin_self, leftJoin_same]

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [0] [[0]]) (table [] [[]])) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [] [])) (by decide)

theorem medial :
    ¬ Binary.Medial (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] []) (table [0] [[0]]) (table [] [[]])) (by decide)

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [leftJoin_self, leftJoin_leftJoin, leftJoin_back]

theorem central :
    ¬ Binary.Central (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftDivisible_of_right (fun _ _ => Finset.subset_union_left)

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightDivisible_of_left (fun _ _ => Finset.subset_union_right)

theorem diassociative :
    Binary.Diassociative (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  PairLaws.flip (PairLaws.first_two leftJoin_self leftJoin_same leftJoin_leftJoin leftJoin_back leftJoin_twice fun a b =>
    leftJoin_absorb (Finset.union_comm b.columns a.columns).subset)

theorem left_regular :
    ¬ Binary.LeftRegular (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem rigid :
    ¬ Binary.Rigid (fun a b => Odbas.Table.leftJoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total fun a b => TableSymmetries.turn_leftJoin b a

end binary.relation.outer_join_right
