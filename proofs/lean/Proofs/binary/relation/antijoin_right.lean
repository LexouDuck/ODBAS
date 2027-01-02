import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.Radicable
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⊲) -/

namespace binary.relation.antijoin_right
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  by
    rintro a b c d rfl rfl; rfl

theorem closed :
    Binary.Closed (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem left_unital :
    ¬ Binary.LeftUnital (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨_, _, h⟩ => absurd
    ((h (blank ∅) (antijoin_blank · ∅)).trans (h (blank {0}) (antijoin_blank · {0})).symm) (by decide)

theorem left_unital_not_unique :
    Binary.NotUnique.LeftUnital (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, (antijoin_blank · ∅)⟩

theorem right_unital :
    ¬ Binary.RightUnital (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun ⟨e, h, _⟩ => absurd
    ((congrArg columns (h (blank ∅))).symm.trans (congrArg columns (h (blank {0})))) (by decide)

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_right (fun _ _ => subset_rfl)

theorem regular :
    Binary.Regular (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a => ⟨blank ∅, (congrArg (antijoin a) (blank_antijoin a ∅)).trans (antijoin_blank a ∅)⟩

theorem uniquely_regular :
    ¬ Binary.UniquelyRegular (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, _, only⟩ := h unit
    exact absurd ((only unit (by decide)).trans (only (blank ∅) (by decide)).symm) (by decide)

theorem left_cancellative :
    ¬ Binary.LeftCancellative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] []) (by decide)) (by decide)

theorem associative :
    ¬ Binary.Associative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem flexible :
    ¬ Binary.Flexible (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem commutative :
    ¬ Binary.Commutative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftAbsorbant_of_right (fun _ _ => subset_rfl)

theorem right_absorbant :
    Binary.RightAbsorbant (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨blank ∅, fun a => blank_antijoin a ∅⟩

theorem idempotent :
    ¬ Binary.Idempotent (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]])) (by decide)

theorem conservative :
    ¬ Binary.Conservative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_zeropotent :
    Binary.LeftZeropotent (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [antijoin_self, blank_antijoin]

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem left_autodistributive :
    ¬ Binary.LeftAutodistributive (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [0] [[0]]) (table [] [[]]) (table [0] [[1]])) (by decide)

theorem right_autodistributive :
    ¬ Binary.RightAutodistributive (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [])) (by decide)

theorem power_associative :
    ¬ Binary.PowerAssociative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => absurd (h (table [] [[]]) 0 1) (by decide)

theorem moufang :
    ¬ Binary.Moufang (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] [[]]) (table [] [[]])) (by decide)

theorem left_alternative :
    ¬ Binary.LeftAlternative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem right_alternative :
    ¬ Binary.RightAlternative (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]])) (by decide)

theorem left_semimedial :
    ¬ Binary.LeftSemimedial (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem right_semimedial :
    ¬ Binary.RightSemimedial (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] [[]]) (table [] [])) (by decide)

theorem medial :
    ¬ Binary.Medial (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (table [] [[]])) (by decide)

theorem jordan_identity :
    Binary.JordanIdentity (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun a b => by
    beta_reduce
    rw [antijoin_self, blank_antijoin, blank_antijoin, blank_antijoin]

theorem central :
    ¬ Binary.Central (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftDivisible_of_right (fun _ _ => subset_rfl)

theorem right_divisible :
    ¬ Binary.RightDivisible (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => by
    obtain ⟨x, hx, _⟩ := h unit unit
    have := mem_unit.mpr rfl; rw [← hx] at this; beta_reduce at this
    obtain ⟨k, m⟩ := mem_antijoin.mp this; exact m (matches_unit k)

theorem left_regular :
    ¬ Binary.LeftRegular (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h => absurd (h (table [] [[]]) (table [] [])) (by decide)

theorem radicable :
    ¬ Binary.Radicable (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  Radicable.not_square (a := table [0] [[0]]) fun x h => by
    have h := congrArg Table.rows ((antijoin_self x).symm.trans h)
    exact absurd (show (∅ : Finset Row) = (table [0] [[0]]).rows from h) (by decide)

theorem rigid :
    ¬ Binary.Rigid (fun a b => Odbas.Table.antijoin b a : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total fun a b => TableSymmetries.turn_antijoin b a

end binary.relation.antijoin_right
