import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⊳) -/

namespace binary.relation.antijoin_left
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) := by
  rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem left_unital :
    ¬ Binary.LeftUnital (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨e, h, _⟩ => absurd
    ((congrArg columns (h (blank ∅))).symm.trans (congrArg columns (h (blank {0})))) (by decide)

theorem right_unital :
    ¬ Binary.RightUnital (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨_, _, h⟩ => absurd
    ((h (blank ∅) (antijoin_blank · ∅)).trans (h (blank {0}) (antijoin_blank · {0})).symm) (by decide)

theorem right_unital_not_unique :
    Binary.NotUnique.RightUnital (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, (antijoin_blank · ∅)⟩

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_left (fun _ _ => subset_rfl)

theorem regular :
    ¬ Binary.Regular (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    -- what is left of a table matches this table
    obtain ⟨x, hx⟩ := h unit
    have := mem_unit.mpr rfl; rw [← hx] at this
    obtain ⟨k, m⟩ := mem_antijoin.mp this
    exact m (matches_self (mem_antijoin.mp k).1)

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem associative :
    ¬ Binary.Associative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem flexible :
    ¬ Binary.Flexible (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem commutative :
    ¬ Binary.Commutative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_absorbant :
    Binary.LeftAbsorbant (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, fun a => blank_antijoin a ∅⟩

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightAbsorbant_of_left (fun _ _ => subset_rfl)

theorem idempotent :
    ¬ Binary.Idempotent (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]])) (by decide)

theorem conservative :
    ¬ Binary.Conservative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent :
    Binary.RightZeropotent (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [antijoin_self, blank_antijoin]

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [])) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [0] [[1]]) (table [] [[]])) (by decide)

theorem power_associative :
    ¬ Binary.PowerAssociative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => absurd (h (table [] [[]]) 0 1) (by decide)

theorem moufang :
    ¬ Binary.Moufang (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] [[]]) (table [] []) (table [] [])) (by decide)

theorem left_alternative :
    ¬ Binary.LeftAlternative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem right_alternative :
    ¬ Binary.RightAlternative (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]]) (table [] [])) (by decide)

theorem medial :
    ¬ Binary.Medial (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (table [] [[]])) (by decide)

theorem jordan_identity :
    Binary.JordanIdentity (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    rw [antijoin_self, antijoin_blank, antijoin_blank]

theorem central :
    ¬ Binary.Central (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [0] []) (table [] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, hx, _⟩ := h unit unit
    have := mem_unit.mpr rfl; rw [← hx] at this
    obtain ⟨k, m⟩ := mem_antijoin.mp this; exact m (matches_unit k)

theorem right_divisible :
    ¬ Binary.RightDivisible (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightDivisible_of_left (fun _ _ => subset_rfl)

theorem left_regular :
    ¬ Binary.LeftRegular (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem radicable :
    ¬ Binary.Radicable (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  Radicable.not_square (a := table [0] [[0]]) fun x h => by
    have h := congrArg Table.rows ((antijoin_self x).symm.trans h)
    exact absurd (show (∅ : Finset Row) = (table [0] [[0]]).rows from h) (by decide)

theorem rigid : ¬ Binary.Rigid (Odbas.Table.antijoin : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total TableSymmetries.turn_antijoin

end binary.relation.antijoin_left
