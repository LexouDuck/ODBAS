import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.NearMisses
import Odbas.PartialTableFacts
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.TableSymmetries

/-! (R, ÷) -/

namespace binary.relation.relational_division
open Odbas Odbas.Table

theorem well_defined : Partial.WellDefined (Partial.results Table.divide) :=
  Partial.wellDefined _

theorem closed : ¬ Partial.Closed (Partial.results Table.divide) := fun h => by
  obtain ⟨_, h⟩ := h (blank ∅) (blank {0}); exact absurd (divide_defined h).1 (by decide)

theorem unital : ¬ Partial.Unital (Partial.results Table.divide) :=
  Partial.unital_of_no_neutral divide_no_neutral

theorem left_unital : ¬ Partial.LeftUnital (Partial.results Table.divide) :=
  fun ⟨e, h, _⟩ => divide_no_left e fun a => ⟨a, h a⟩

theorem right_unital : ¬ Partial.RightUnital (Partial.results Table.divide) :=
  fun ⟨_, _, h⟩ => absurd
    ((h (blank ∅) (divide_no_column · rfl)).trans (h unit (divide_no_column · rfl)).symm) (by decide)

theorem right_unital_not_unique :
    Partial.NotUnique.RightUnital (Odbas.Partial.results Odbas.Table.divide) :=
  ⟨blank ∅, (divide_no_column · rfl)⟩

theorem inversible : ¬ Partial.Inversible (Partial.results Table.divide) :=
  Partial.inversible_of_no_neutral divide_no_neutral

theorem left_inversible : ¬ Partial.LeftInversible (Partial.results Table.divide) :=
  Partial.leftInversible_of_no_neutral divide_no_neutral

theorem right_inversible : ¬ Partial.RightInversible (Partial.results Table.divide) :=
  Partial.rightInversible_of_no_neutral divide_no_neutral

theorem weakly_inversible : ¬ Partial.WeaklyInversible (Partial.results Table.divide) :=
  divide_not_weaklyInversible

theorem regular : ¬ Partial.Regular (Partial.results Table.divide) := divide_not_regular

theorem uniquely_regular : ¬ Partial.UniquelyRegular (Partial.results Table.divide) :=
  fun h => divide_not_regular fun a => by
    obtain ⟨x, ⟨⟨y, h⟩, _⟩, _⟩ := h a; exact ⟨x, y, h⟩

theorem left_cancellative : ¬ Partial.LeftCancellative (Partial.results Table.divide) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (table [] []) (by decide) (by decide)) (by decide)

theorem right_cancellative : ¬ Partial.RightCancellative (Partial.results Table.divide) :=
  fun h =>
    absurd (h (table [0] []) (table [0] [[0]]) (table [0] [[1]]) (table [] [[]]) (by decide) (by decide)) (by decide)

theorem associative : ¬ Partial.Associative (Partial.results Table.divide) := fun h =>
  absurd ((Partial.associative_iff _).mp h (table [] []) (table [0] []) (table [0] [])) (by decide)

theorem flexible : ¬ Partial.Flexible (Partial.results Table.divide) := fun h =>
  absurd ((Partial.flexible_iff _).mp h (table [0] []) (table [] [])) (by decide)

theorem commutative : ¬ Partial.Commutative (Partial.results Table.divide) := fun h =>
  absurd ((Partial.commutative_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem centerless : ¬ Partial.Centerless (Partial.results Table.divide) :=
  Partial.centerless_of_no_neutral divide_no_neutral

theorem anticommutative : ¬ Partial.Anticommutative (Partial.results Table.divide) :=
  Partial.anticommutative_of_no_neutral divide_no_neutral

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (Partial.results Table.divide) :=
  Partial.leftAnticommutative_of_no_neutral divide_no_neutral

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (Partial.results Table.divide) :=
  Partial.rightAnticommutative_of_no_neutral divide_no_neutral

theorem absorbant : ¬ Partial.Absorbant (Partial.results Table.divide) :=
  fun ⟨e, h⟩ => divide_no_left e fun a => ⟨e, (h a).2⟩

theorem left_absorbant : ¬ Partial.LeftAbsorbant (Partial.results Table.divide) :=
  fun ⟨e, h⟩ => divide_no_left e fun _ => ⟨e, h _⟩

theorem right_absorbant : ¬ Partial.RightAbsorbant (Partial.results Table.divide) :=
  fun ⟨e, h⟩ => by
    have c := divide_defined (h (blank ∅))
    have d := divide_defined (h (blank {0}))
    rw [Finset.subset_empty.mp c.1] at d
    exact absurd d.2 (by decide)

theorem idempotent : ¬ Partial.Idempotent (Partial.results Table.divide) := fun h =>
  absurd (h (table [0] [])) (by decide)

theorem conservative : ¬ Partial.Conservative (Partial.results Table.divide) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem unipotent : ¬ Partial.Unipotent (Partial.results Table.divide) := fun h =>
  absurd ((Partial.unipotent_iff _).mp h (table [] []) (table [] [[]])) (by decide)

theorem periodic : ¬ Partial.Periodic (Partial.results Table.divide) :=
  Partial.periodic_of_no_neutral divide_no_neutral

theorem left_zeropotent : ¬ Partial.LeftZeropotent (Partial.results Table.divide) :=
  fun h =>
    absurd ((Partial.leftZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent : ¬ Partial.RightZeropotent (Partial.results Table.divide) :=
  fun h =>
    absurd ((Partial.rightZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem left_unar : ¬ Partial.LeftUnar (Partial.results Table.divide) := fun h =>
  absurd ((Partial.leftUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar : ¬ Partial.RightUnar (Partial.results Table.divide) := fun h =>
  absurd ((Partial.rightUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero : ¬ Partial.LeftZero (Partial.results Table.divide) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero : ¬ Partial.RightZero (Partial.results Table.divide) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (Partial.results Table.divide) := fun h =>
  absurd ((Partial.leftAutodistributive_iff _).mp h (table [] []) (table [0] []) (table [0] [])) (by decide)

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (Partial.results Table.divide) := fun h =>
  absurd ((Partial.rightAutodistributive_iff _).mp h (table [0] []) (table [0] []) (table [] [])) (by decide)

theorem power_associative : ¬ Partial.PowerAssociative (Partial.results Table.divide) :=
  fun h =>
    absurd ((Partial.powerAssociative_iff _).mp h (table [0] []) 0 1) (by decide)

theorem moufang : ¬ Partial.Moufang (Partial.results Table.divide) := fun h =>
  absurd ((Partial.moufang_iff _).mp h (table [0] []) (table [] []) (table [] [])) (by decide)

theorem left_alternative : ¬ Partial.LeftAlternative (Partial.results Table.divide) :=
  fun h =>
    absurd ((Partial.leftAlternative_iff _).mp h (table [0] []) (table [0] [])) (by decide)

theorem right_alternative : ¬ Partial.RightAlternative (Partial.results Table.divide) :=
  fun h =>
    absurd ((Partial.rightAlternative_iff _).mp h (table [0] []) (table [] [])) (by decide)

theorem left_semimedial : ¬ Partial.LeftSemimedial (Partial.results Table.divide) :=
  fun h =>
    absurd ((Partial.leftSemimedial_iff _).mp h (table [] []) (table [0] []) (table [0] [])) (by decide)

theorem right_semimedial : ¬ Partial.RightSemimedial (Partial.results Table.divide) :=
  fun h =>
    absurd ((Partial.rightSemimedial_iff _).mp h (table [0] []) (table [] []) (table [] [])) (by decide)

theorem medial : ¬ Partial.Medial (Partial.results Table.divide) := fun h =>
  absurd ((Partial.medial_iff _).mp h (table [] []) (table [] []) (table [0] []) (table [0] [])) (by decide)

theorem jordan_identity : Partial.JordanIdentity (Partial.results Table.divide) :=
  divide_jordanIdentity

theorem central : ¬ Partial.Central (Partial.results Table.divide) := fun h =>
  absurd ((Partial.central_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible : ¬ Partial.LeftDivisible (Partial.results Table.divide) :=
  fun h => by
    obtain ⟨x, _, only⟩ := h (table [0] [[0]]) unit
    exact absurd ((only (table [0] [[0]]) (by decide)).trans
      (only (table [0] [[0], [1]]) (by decide)).symm) (by decide)

theorem right_divisible : ¬ Partial.RightDivisible (Partial.results Table.divide) :=
  fun h => by
    obtain ⟨_, h, _⟩ := h (blank ∅) (blank {0})
    exact absurd ((divide_defined h).2.trans (Finset.empty_sdiff _)) (by decide)

theorem left_involutory : ¬ Partial.LeftInvolutory (Odbas.Partial.results Odbas.Table.divide) :=
  Repeats.not_closed closed

theorem torsion_free : ¬ Partial.TorsionFree (Odbas.Partial.results Odbas.Table.divide) :=
  Repeats.not_unital well_defined unital

theorem diassociative : ¬ Partial.Diassociative (Odbas.Partial.results Odbas.Table.divide) :=
  Repeats.not_flexible flexible

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (Odbas.Partial.results Odbas.Table.divide) :=
  Repeats.not_complete_of (z := blank ∅) (b := blank {0}) (fun v h => Option.some.inj (Eq.trans (Eq.symm h) (by decide))) (by decide)

theorem semisymmetric : ¬ Partial.Semisymmetric (Odbas.Partial.results Odbas.Table.divide) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property : ¬ Partial.InverseProperty (Odbas.Partial.results Odbas.Table.divide) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (Odbas.Partial.results Odbas.Table.divide) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (Odbas.Partial.results Odbas.Table.divide) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (Odbas.Partial.results Odbas.Table.divide) :=
  Partial.not_simple_of closed

theorem left_regular : ¬ Partial.LeftRegular (Odbas.Partial.results Odbas.Table.divide) :=
  fun h => by
  have h := h (table [0] []) (table [] [[]]) (table [] [])
  revert h; decide

theorem radicable : ¬ Partial.Radicable (Odbas.Partial.results Odbas.Table.divide) :=
  Radicable.Parts.not_square (a := table [0] [[0]]) fun x h => by
    simp only [Partial.results, Table.divide, subset_refl, if_true, Option.some.injEq, Table.ext_iff, sdiff_self] at h
    exact absurd h.1 (by decide)

theorem rigid : ¬ Partial.Rigid (Odbas.Partial.results Odbas.Table.divide) :=
  TableSymmetries.part TableSymmetries.turn_divide

end binary.relation.relational_division
