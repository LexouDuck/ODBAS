import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.PairLaws
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⋊) -/

namespace binary.relation.semijoin_right
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  by
    rintro a b c d rfl rfl; rfl

theorem closed :
    Binary.Closed (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem left_unital :
    Binary.LeftUnital (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨unit, semijoin_unit, fun _ => semijoin_neutral⟩

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨e, h, _⟩ => absurd
    ((congrArg columns (h (blank ∅))).symm.trans (congrArg columns (h (blank {0})))) (by decide)

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_right (fun _ _ => subset_rfl)

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, _, only⟩ := h unit
    exact absurd ((only unit (by decide)).trans (only (table [0] [[0]]) (by decide)).symm) (by decide)

theorem uniquely_regular_not_unique :
    Binary.NotUnique.UniquelyRegular (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a =>
  ⟨a, by simp only [semijoin_self], by simp only [semijoin_self]⟩

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem associative :
    ¬ Binary.Associative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [] [[]]) (table [0] [[1]])) (by decide)

theorem flexible :
    Binary.Flexible (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b =>
    (semijoin_semijoin a b).trans (semijoin_back a b).symm

theorem commutative :
    ¬ Binary.Commutative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftAbsorbant_of_right (fun _ _ => subset_rfl)

theorem right_absorbant :
    Binary.RightAbsorbant (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, fun a => semijoin_blank a ∅⟩

theorem idempotent :
    Binary.Idempotent (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  semijoin_self

theorem conservative :
    ¬ Binary.Conservative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [[0]])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] [[]])) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [0] [[1]]) (table [] [[]])) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [0] [[1]])) (by decide)

theorem moufang :
    ¬ Binary.Moufang (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [0] [[1]])) (by decide)

theorem left_alternative :
    Binary.LeftAlternative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [semijoin_self, semijoin_twice]

theorem right_alternative :
    Binary.RightAlternative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [semijoin_self, semijoin_same]

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [0] [[1]]) (table [] [[]])) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [0] [[0]]) (table [0] [[1]])) (by decide)

theorem medial :
    ¬ Binary.Medial (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [] [[]]) (table [0] [[1]]) (table [] [[]])) (by decide)

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [semijoin_self, semijoin_semijoin, semijoin_back]

theorem central :
    ¬ Binary.Central (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftDivisible_of_right (fun _ _ => subset_rfl)

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, hx, _⟩ := h (blank ∅) unit
    have := mem_unit.mpr rfl; rw [← hx] at this; beta_reduce at this
    obtain ⟨_, _, k, _⟩ := mem_semijoin.mp this; exact Finset.notMem_empty _ k

theorem diassociative :
    Binary.Diassociative (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  PairLaws.flip (PairLaws.first_two semijoin_self semijoin_same semijoin_semijoin semijoin_back semijoin_twice fun a b =>
    Table.ext rfl (Finset.ext fun r => by
      rw [mem_semijoin, mem_semijoin]
      refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
      obtain ⟨m, s, hs, k⟩ := h
      exact ⟨s, mem_semijoin.mpr ⟨hs, r, m, agree_comm.mp k⟩, k⟩))

theorem left_regular :
    ¬ Binary.LeftRegular (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => absurd (h (table [] [[]]) (table [0] [])) (by decide)

theorem rigid :
    ¬ Binary.Rigid (fun a b => Odbas.Table.semijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total fun a b => TableSymmetries.turn_semijoin b a

end binary.relation.semijoin_right
