import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.PartialTableFacts
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.TableSymmetries

/-! (R, ∖) -/

namespace binary.relation.diff
open Odbas Odbas.Table

theorem well_defined : Partial.WellDefined (Partial.results Table.diff) :=
  Partial.wellDefined _

theorem closed : ¬ Partial.Closed (Partial.results Table.diff) :=
  same_not_closed onRows_same

theorem unital : ¬ Partial.Unital (Partial.results Table.diff) :=
  Partial.unital_of_no_neutral (same_no_neutral onRows_same)

theorem left_unital : ¬ Partial.LeftUnital (Partial.results Table.diff) :=
  same_not_leftUnital onRows_same

theorem right_unital : ¬ Partial.RightUnital (Partial.results Table.diff) :=
  same_not_rightUnital onRows_same

theorem inversible : ¬ Partial.Inversible (Partial.results Table.diff) :=
  Partial.inversible_of_no_neutral (same_no_neutral onRows_same)

theorem left_inversible : ¬ Partial.LeftInversible (Partial.results Table.diff) :=
  Partial.leftInversible_of_no_neutral (same_no_neutral onRows_same)

theorem right_inversible : ¬ Partial.RightInversible (Partial.results Table.diff) :=
  Partial.rightInversible_of_no_neutral (same_no_neutral onRows_same)

theorem weakly_inversible : ¬ Partial.WeaklyInversible (Partial.results Table.diff) :=
  same_not_weaklyInversible onRows_same

theorem regular : ¬ Partial.Regular (Partial.results Table.diff) := fun h => by
  -- what is left of a table has none of its rows
  obtain ⟨x, y, h, k⟩ := h unit
  have r := mem_unit.mpr rfl
  have r' := r
  rw [(onRows_eq.mp k).2.2, (onRows_eq.mp h).2.2] at r'
  exact (Finset.mem_sdiff.mp r').2 r

theorem uniquely_regular : ¬ Partial.UniquelyRegular (Partial.results Table.diff) :=
  fun h => regular fun a => by
    obtain ⟨x, ⟨⟨y, h⟩, _⟩, _⟩ := h a; exact ⟨x, y, h⟩

theorem left_cancellative : ¬ Partial.LeftCancellative (Partial.results Table.diff) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (table [] []) (by decide) (by decide)) (by decide)

theorem right_cancellative : ¬ Partial.RightCancellative (Partial.results Table.diff) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (table [] []) (by decide) (by decide)) (by decide)

theorem associative : ¬ Partial.Associative (Partial.results Table.diff) := fun h =>
  absurd ((Partial.associative_iff _).mp h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem flexible : ¬ Partial.Flexible (Partial.results Table.diff) := fun h =>
  absurd ((Partial.flexible_iff _).mp h (table [] [[]]) (table [] [])) (by decide)

theorem commutative : ¬ Partial.Commutative (Partial.results Table.diff) := fun h =>
  absurd ((Partial.commutative_iff _).mp h (table [] []) (table [] [[]])) (by decide)

theorem centerless : ¬ Partial.Centerless (Partial.results Table.diff) :=
  Partial.centerless_of_no_neutral (same_no_neutral onRows_same)

theorem anticommutative : ¬ Partial.Anticommutative (Partial.results Table.diff) :=
  Partial.anticommutative_of_no_neutral (same_no_neutral onRows_same)

theorem left_anticommutative : ¬ Partial.LeftAnticommutative (Partial.results Table.diff) :=
  Partial.leftAnticommutative_of_no_neutral (same_no_neutral onRows_same)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (Partial.results Table.diff) :=
  Partial.rightAnticommutative_of_no_neutral (same_no_neutral onRows_same)

theorem absorbant : ¬ Partial.Absorbant (Partial.results Table.diff) :=
  same_not_absorbant onRows_same

theorem left_absorbant : ¬ Partial.LeftAbsorbant (Partial.results Table.diff) :=
  same_not_leftAbsorbant onRows_same

theorem right_absorbant : ¬ Partial.RightAbsorbant (Partial.results Table.diff) :=
  same_not_rightAbsorbant onRows_same

theorem idempotent : ¬ Partial.Idempotent (Partial.results Table.diff) := fun h =>
  absurd (h (table [] [[]])) (by decide)

theorem conservative : ¬ Partial.Conservative (Partial.results Table.diff) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem unipotent : ¬ Partial.Unipotent (Partial.results Table.diff) := fun h =>
  absurd ((Partial.unipotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem periodic : ¬ Partial.Periodic (Partial.results Table.diff) :=
  Partial.periodic_of_no_neutral (same_no_neutral onRows_same)

theorem left_zeropotent : ¬ Partial.LeftZeropotent (Partial.results Table.diff) := fun h =>
  absurd ((Partial.leftZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent : ¬ Partial.RightZeropotent (Partial.results Table.diff) :=
  fun h =>
    absurd ((Partial.rightZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem left_unar : ¬ Partial.LeftUnar (Partial.results Table.diff) := fun h =>
  absurd ((Partial.leftUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar : ¬ Partial.RightUnar (Partial.results Table.diff) := fun h =>
  absurd ((Partial.rightUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero : ¬ Partial.LeftZero (Partial.results Table.diff) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero : ¬ Partial.RightZero (Partial.results Table.diff) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (Partial.results Table.diff) := fun h =>
  absurd ((Partial.leftAutodistributive_iff _).mp h (table [] [[]]) (table [] []) (table [] [])) (by decide)

theorem right_autodistributive :
    Partial.RightAutodistributive (Partial.results Table.diff) :=
  diff_rightAutodistributive

theorem power_associative : ¬ Partial.PowerAssociative (Partial.results Table.diff) :=
  fun h =>
    absurd ((Partial.powerAssociative_iff _).mp h (table [] [[]]) 0 1) (by decide)

theorem moufang : ¬ Partial.Moufang (Partial.results Table.diff) := fun h =>
  absurd ((Partial.moufang_iff _).mp h (table [] [[]]) (table [] []) (table [] [])) (by decide)

theorem left_alternative : ¬ Partial.LeftAlternative (Partial.results Table.diff) :=
  fun h =>
    absurd ((Partial.leftAlternative_iff _).mp h (table [] [[]]) (table [] [[]])) (by decide)

theorem right_alternative : ¬ Partial.RightAlternative (Partial.results Table.diff) :=
  fun h =>
    absurd ((Partial.rightAlternative_iff _).mp h (table [] [[]]) (table [] [[]])) (by decide)

theorem left_semimedial : ¬ Partial.LeftSemimedial (Partial.results Table.diff) := fun h =>
  absurd ((Partial.leftSemimedial_iff _).mp h (table [] [[]]) (table [] []) (table [] [[]])) (by decide)

theorem right_semimedial : ¬ Partial.RightSemimedial (Partial.results Table.diff) :=
  fun h =>
    absurd ((Partial.rightSemimedial_iff _).mp h (table [] [[]]) (table [] [[]]) (table [] [])) (by decide)

theorem medial : ¬ Partial.Medial (Partial.results Table.diff) := fun h =>
  absurd ((Partial.medial_iff _).mp h (table [] [[]]) (table [] []) (table [] [[]]) (table [] [[]])) (by decide)

theorem jordan_identity : Partial.JordanIdentity (Partial.results Table.diff) :=
  diff_jordanIdentity

theorem central : ¬ Partial.Central (Partial.results Table.diff) := fun h =>
  absurd ((Partial.central_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible : ¬ Partial.LeftDivisible (Partial.results Table.diff) :=
  same_not_leftDivisible onRows_same

theorem right_divisible : ¬ Partial.RightDivisible (Partial.results Table.diff) :=
  same_not_rightDivisible onRows_same

theorem left_involutory : ¬ Partial.LeftInvolutory (Odbas.Partial.results Odbas.Table.diff) :=
  Repeats.not_closed closed

theorem torsion_free : ¬ Partial.TorsionFree (Odbas.Partial.results Odbas.Table.diff) :=
  Repeats.not_unital well_defined unital

theorem diassociative : ¬ Partial.Diassociative (Odbas.Partial.results Odbas.Table.diff) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (Odbas.Partial.results Odbas.Table.diff) :=
  Repeats.not_complete_of (z := blank ∅) (b := blank {0}) (fun v h => Option.some.inj (Eq.trans (Eq.symm h) (by decide))) (by decide)

theorem semisymmetric : ¬ Partial.Semisymmetric (Odbas.Partial.results Odbas.Table.diff) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property : ¬ Partial.InverseProperty (Odbas.Partial.results Odbas.Table.diff) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (Odbas.Partial.results Odbas.Table.diff) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (Odbas.Partial.results Odbas.Table.diff) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (Odbas.Partial.results Odbas.Table.diff) :=
  Partial.not_simple_of closed

theorem left_regular : ¬ Partial.LeftRegular (Odbas.Partial.results Odbas.Table.diff) :=
  fun h => by
  have h := h (table [] [[]]) (table [] []) (table [] [[]])
  revert h; decide

theorem radicable : ¬ Partial.Radicable (Odbas.Partial.results Odbas.Table.diff) :=
  Radicable.Parts.not_square (a := table [0] [[0]]) fun x h => by
    simp only [Partial.results, Table.diff, Table.onRows, dif_pos, sdiff_self, Option.some.injEq, Table.ext_iff] at h
    exact absurd h.2 (by decide)

theorem rigid : ¬ Partial.Rigid (Odbas.Partial.results Odbas.Table.diff) :=
  TableSymmetries.part (TableSymmetries.turn_onRows (fun a b => a ∧ ¬ b) fun _ _ _ => Finset.mem_sdiff)

end binary.relation.diff
