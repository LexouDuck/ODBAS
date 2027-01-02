import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.PairLaws
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⋉) -/

namespace binary.relation.semijoin_left
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) := by
  rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem left_unital :
    ¬ Binary.LeftUnital (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨e, h, _⟩ => absurd
    ((congrArg columns (h (blank ∅))).symm.trans (congrArg columns (h (blank {0})))) (by decide)

theorem right_unital :
    Binary.RightUnital (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨unit, semijoin_unit, fun _ => semijoin_neutral⟩

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_left (fun _ _ => subset_rfl)

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, _, only⟩ := h unit
    exact absurd ((only unit (by decide)).trans (only (table [0] [[0]]) (by decide)).symm) (by decide)

theorem uniquely_regular_not_unique :
    Binary.NotUnique.UniquelyRegular (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a =>
  ⟨a, by simp only [semijoin_self], by simp only [semijoin_self]⟩

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem associative :
    ¬ Binary.Associative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [0] [[1]])) (by decide)

theorem flexible :
    Binary.Flexible (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b =>
    (semijoin_back a b).trans (semijoin_semijoin a b).symm

theorem commutative :
    ¬ Binary.Commutative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_absorbant :
    Binary.LeftAbsorbant (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, fun a => semijoin_blank a ∅⟩

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightAbsorbant_of_left (fun _ _ => subset_rfl)

theorem idempotent :
    Binary.Idempotent (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  semijoin_self

theorem conservative :
    ¬ Binary.Conservative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [0] [[1]])) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [] [[]]) (table [0] [[1]])) (by decide)

theorem moufang :
    ¬ Binary.Moufang (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [0] [[0], [1]]) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem left_alternative :
    Binary.LeftAlternative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [semijoin_self, semijoin_same]

theorem right_alternative :
    Binary.RightAlternative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [semijoin_self, semijoin_twice]

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [0] [[1]])) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [] [[]]) (table [0] [[1]])) (by decide)

theorem medial :
    ¬ Binary.Medial (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] [[]]) (table [] [[]]) (table [0] [[0]]) (table [0] [[1]])) (by decide)

theorem jordan_identity :
    Binary.JordanIdentity (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [semijoin_self, semijoin_back, semijoin_semijoin]

theorem central :
    ¬ Binary.Central (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [0] []) (table [] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, hx, _⟩ := h (blank ∅) unit
    have := mem_unit.mpr rfl; rw [← hx] at this
    obtain ⟨_, _, k, _⟩ := mem_semijoin.mp this; exact Finset.notMem_empty _ k

theorem right_divisible :
    ¬ Binary.RightDivisible (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightDivisible_of_left (fun _ _ => subset_rfl)

theorem diassociative :
    Binary.Diassociative (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  PairLaws.first_two semijoin_self semijoin_same semijoin_semijoin semijoin_back semijoin_twice fun a b =>
    Table.ext rfl (Finset.ext fun r => by
      rw [mem_semijoin, mem_semijoin]
      refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
      obtain ⟨m, s, hs, k⟩ := h
      exact ⟨s, mem_semijoin.mpr ⟨hs, r, m, agree_comm.mp k⟩, k⟩)

theorem left_regular :
    Binary.LeftRegular (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  semijoin_back

theorem rigid : ¬ Binary.Rigid (Odbas.Table.semijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total TableSymmetries.turn_semijoin

end binary.relation.semijoin_left
