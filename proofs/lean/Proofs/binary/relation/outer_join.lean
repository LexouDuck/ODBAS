import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.PairLaws
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⟗) -/

namespace binary.relation.outer_join
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) := by
  rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital : Binary.Unital (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, fun a => ⟨fullJoin_blank a, (fullJoin_comm _ _).trans (fullJoin_blank a)⟩,
    fun e h => (fullJoin_blank e).symm.trans (h (blank ∅)).2⟩

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_left (fun _ _ => Finset.subset_union_left)

theorem uniquely_regular :
    Binary.UniquelyRegular (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a => by
    refine ⟨a, ⟨by rw [fullJoin_self, fullJoin_self], by rw [fullJoin_self, fullJoin_self]⟩, ?_⟩
    rintro x ⟨h, k⟩
    rw [fullJoin_comm _ a, fullJoin_same] at h
    rw [fullJoin_comm _ x, fullJoin_same, fullJoin_comm] at k
    exact k.symm.trans h

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem associative :
    ¬ Binary.Associative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem commutative :
    Binary.Commutative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fullJoin_comm

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftAbsorbant_of_right (fun _ _ => Finset.subset_union_right)

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightAbsorbant_of_left (fun _ _ => Finset.subset_union_left)

theorem idempotent :
    Binary.Idempotent (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fullJoin_self

theorem conservative :
    ¬ Binary.Conservative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [1] [])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem periodic :
    ¬ Binary.Periodic (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨e, h, p⟩ => by
    obtain rfl : e = blank ∅ := (fullJoin_blank e).symm.trans (h (blank ∅)).2
    have same : ∀ n, Binary.power Table.fullJoin unit n = unit := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (Table.fullJoin · unit) ih).trans (fullJoin_self _)
    obtain ⟨n, hn⟩ := p unit
    exact absurd ((same n).symm.trans hn) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [])) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem moufang :
    ¬ Binary.Moufang (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem left_alternative :
    Binary.LeftAlternative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [fullJoin_self, fullJoin_same]

theorem right_alternative :
    Binary.RightAlternative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [fullJoin_self, fullJoin_comm b, fullJoin_comm _ a, fullJoin_same]

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] []) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem medial :
    ¬ Binary.Medial (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [0] []) (table [0] [[0]]) (table [] [[]])) (by decide)

theorem central :
    ¬ Binary.Central (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftDivisible_of_right (fun _ _ => Finset.subset_union_right)

theorem right_divisible :
    ¬ Binary.RightDivisible (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightDivisible_of_left (fun _ _ => Finset.subset_union_left)

theorem diassociative :
    Binary.Diassociative (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  PairLaws.commutative fullJoin_self fullJoin_comm fullJoin_same

theorem left_regular :
    Binary.LeftRegular (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => (fullJoin_comm _ _).trans (fullJoin_same a b)

theorem rigid : ¬ Binary.Rigid (Odbas.Table.fullJoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total TableSymmetries.turn_fullJoin

end binary.relation.outer_join
