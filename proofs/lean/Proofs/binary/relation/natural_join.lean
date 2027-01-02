import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Symmetries
import Odbas.TableFacts
import Odbas.TableSymmetries

/-! (R, ⋈) -/

namespace binary.relation.natural_join
open Odbas Odbas.Table

theorem well_defined :
    Binary.WellDefined (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := by
  rintro a b c d rfl rfl; rfl

theorem closed : Binary.Closed (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun _ _ => ⟨_, rfl⟩

theorem unital : Binary.Unital (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  ⟨unit, fun a => ⟨join_unit a, (join_comm _ _).trans (join_unit a)⟩,
    fun e h => (join_unit e).symm.trans (h unit).2⟩

theorem weakly_inversible :
    ¬ Binary.WeaklyInversible (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_weaklyInversible_of_left (fun _ _ => Finset.subset_union_left)

theorem left_cancellative :
    ¬ Binary.LeftCancellative (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem right_cancellative :
    ¬ Binary.RightCancellative (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (by decide)) (by decide)

theorem associative :
    Binary.Associative (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := join_assoc

theorem commutative :
    Binary.Commutative (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := join_comm

theorem left_absorbant :
    ¬ Binary.LeftAbsorbant (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftAbsorbant_of_right (fun _ _ => Finset.subset_union_right)

theorem right_absorbant :
    ¬ Binary.RightAbsorbant (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightAbsorbant_of_left (fun _ _ => Finset.subset_union_left)

theorem idempotent :
    Binary.Idempotent (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := join_self

theorem conservative :
    ¬ Binary.Conservative (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [[0]])) (by decide)

theorem unipotent :
    ¬ Binary.Unipotent (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_zeropotent :
    ¬ Binary.LeftZeropotent (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent :
    ¬ Binary.RightZeropotent (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_unar :
    ¬ Binary.LeftUnar (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar :
    ¬ Binary.RightUnar (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero :
    ¬ Binary.LeftZero (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero :
    ¬ Binary.RightZero (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) := fun h =>
  absurd (h (table [] []) (table [] [[]])) (by decide)

theorem central : ¬ Binary.Central (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible :
    ¬ Binary.LeftDivisible (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_leftDivisible_of_right (fun _ _ => Finset.subset_union_right)

theorem right_divisible :
    ¬ Binary.RightDivisible (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  not_rightDivisible_of_left (fun _ _ => Finset.subset_union_left)

theorem rigid : ¬ Binary.Rigid (Odbas.Table.join : Odbas.Table → Odbas.Table → Odbas.Table) :=
  TableSymmetries.total TableSymmetries.turn_join

end binary.relation.natural_join
