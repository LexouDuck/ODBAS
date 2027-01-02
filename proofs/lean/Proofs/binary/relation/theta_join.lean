import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.PartialTableFacts
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.TableSymmetries

/-! (R, ⋈_θ) -/

namespace binary.relation.theta_join
open Odbas Odbas.Table
variable (θ : Row → Bool)
set_option linter.unusedSectionVars false

theorem well_defined : Partial.WellDefined (Partial.results (Odbas.Table.thetaJoin θ)) :=
  Partial.wellDefined _

theorem closed :
    ¬ ∀ (θ : Row → Bool), Partial.Closed (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_closed (h fun _ => true)

theorem unital :
    ¬ ∀ (θ : Row → Bool), Partial.Unital (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => by
    obtain ⟨_, h, _⟩ := h fun _ => false; exact thetaJoin_false (h unit).1

theorem left_unital :
    ¬ ∀ (θ : Row → Bool), Partial.LeftUnital (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => by
    obtain ⟨_, h, _⟩ := h fun _ => false; exact thetaJoin_false (h unit)

theorem right_unital :
    ¬ ∀ (θ : Row → Bool), Partial.RightUnital (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => by
    obtain ⟨_, h, _⟩ := h fun _ => false; exact thetaJoin_false (h unit)

theorem inversible :
    ¬ ∀ (θ : Row → Bool), Partial.Inversible (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_inversible (h fun _ => true)

theorem left_inversible :
    ¬ ∀ (θ : Row → Bool), Partial.LeftInversible (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_leftInversible (h fun _ => true)

theorem right_inversible :
    ¬ ∀ (θ : Row → Bool), Partial.RightInversible (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_rightInversible (h fun _ => true)

theorem weakly_inversible :
    ¬ ∀ (θ : Row → Bool), Partial.WeaklyInversible (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_weaklyInversible (h fun _ => true)

theorem regular :
    ¬ ∀ (θ : Row → Bool), Partial.Regular (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_regular (h fun _ => true)

theorem uniquely_regular :
    ¬ ∀ (θ : Row → Bool), Partial.UniquelyRegular (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_uniquelyRegular (h fun _ => true)

theorem left_cancellative :
    ¬ ∀ (θ : Row → Bool), Partial.LeftCancellative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd (h (fun _ => true) (table [] []) (table [] []) (table [] [[]]) (table [] []) (by decide) (by decide)) (by decide)

theorem right_cancellative :
    ¬ ∀ (θ : Row → Bool), Partial.RightCancellative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd (h (fun _ => true) (table [] []) (table [] []) (table [] [[]]) (table [] []) (by decide) (by decide)) (by decide)

theorem associative :
    ¬ ∀ (θ : Row → Bool), Partial.Associative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.associative_iff _).mp (h (fun r => r ≠ ∅)) (table [] [[]]) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem flexible : Partial.Flexible (Partial.results (Odbas.Table.thetaJoin θ)) :=
  Partial.flexible_of_commutative (thetaJoin_commutative θ)

theorem commutative : Partial.Commutative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  thetaJoin_commutative θ

theorem anticommutative :
    ¬ ∀ (θ : Row → Bool), Partial.Anticommutative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_anticommutative (h fun _ => true)

theorem left_anticommutative :
    ¬ ∀ (θ : Row → Bool), Partial.LeftAnticommutative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_leftAnticommutative (h fun _ => true)

theorem right_anticommutative :
    ¬ ∀ (θ : Row → Bool), Partial.RightAnticommutative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_rightAnticommutative (h fun _ => true)

theorem absorbant :
    ¬ ∀ (θ : Row → Bool), Partial.Absorbant (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_absorbant (h fun _ => true)

theorem left_absorbant :
    ¬ ∀ (θ : Row → Bool), Partial.LeftAbsorbant (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_leftAbsorbant (h fun _ => true)

theorem right_absorbant :
    ¬ ∀ (θ : Row → Bool), Partial.RightAbsorbant (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_rightAbsorbant (h fun _ => true)

theorem idempotent :
    ¬ ∀ (θ : Row → Bool), Partial.Idempotent (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_idempotent (h fun _ => true)

theorem conservative :
    ¬ ∀ (θ : Row → Bool), Partial.Conservative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd (h (fun _ => true) (table [] []) (table [0] [[0]])) (by decide)

theorem unipotent :
    ¬ ∀ (θ : Row → Bool), Partial.Unipotent (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.unipotent_iff _).mp (h (fun _ => true)) (table [] []) (table [0] [])) (by decide)

theorem periodic :
    ¬ ∀ (θ : Row → Bool), Partial.Periodic (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_periodic (h fun _ => true)

theorem left_zeropotent :
    ¬ ∀ (θ : Row → Bool), Partial.LeftZeropotent (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.leftZeropotent_iff _).mp (h (fun _ => true)) (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent :
    ¬ ∀ (θ : Row → Bool), Partial.RightZeropotent (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.rightZeropotent_iff _).mp (h (fun _ => true)) (table [] []) (table [0] [])) (by decide)

theorem left_unar :
    ¬ ∀ (θ : Row → Bool), Partial.LeftUnar (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.leftUnar_iff _).mp (h (fun _ => true)) (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar :
    ¬ ∀ (θ : Row → Bool), Partial.RightUnar (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.rightUnar_iff _).mp (h (fun _ => true)) (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero :
    ¬ ∀ (θ : Row → Bool), Partial.LeftZero (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd (h (fun _ => true) (table [] []) (table [0] [])) (by decide)

theorem right_zero :
    ¬ ∀ (θ : Row → Bool), Partial.RightZero (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd (h (fun _ => true) (table [] []) (table [] [[]])) (by decide)

theorem left_autodistributive :
    ¬ ∀ (θ : Row → Bool), Partial.LeftAutodistributive (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.leftAutodistributive_iff _).mp (h (fun _ => true)) (table [0] []) (table [] []) (table [] [])) (by decide)

theorem right_autodistributive :
    ¬ ∀ (θ : Row → Bool), Partial.RightAutodistributive (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.rightAutodistributive_iff _).mp (h (fun _ => true)) (table [0] []) (table [] []) (table [] [])) (by decide)

theorem power_associative :
    Partial.PowerAssociative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  thetaJoin_powerAssociative θ

theorem moufang :
    ¬ ∀ (θ : Row → Bool), Partial.Moufang (Partial.results (Odbas.Table.thetaJoin θ)) := fun h =>
  absurd ((Partial.moufang_iff _).mp (h (fun r => r ≠ ∅)) (table [] [[]]) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem left_alternative :
    ¬ ∀ (θ : Row → Bool), Partial.LeftAlternative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.leftAlternative_iff _).mp (h (fun r => r ≠ ∅)) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem right_alternative :
    ¬ ∀ (θ : Row → Bool), Partial.RightAlternative (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.rightAlternative_iff _).mp (h (fun r => r ≠ ∅)) (table [] [[]]) (table [0] [[0]])) (by decide)

theorem left_semimedial :
    ¬ ∀ (θ : Row → Bool), Partial.LeftSemimedial (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.leftSemimedial_iff _).mp (h (fun r => r ≠ ∅)) (table [] [[]]) (table [0] [[0]]) (table [1] [[0]])) (by decide)

theorem right_semimedial :
    ¬ ∀ (θ : Row → Bool), Partial.RightSemimedial (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h =>
    absurd ((Partial.rightSemimedial_iff _).mp (h (fun r => r ≠ ∅)) (table [] [[]]) (table [0] [[0]]) (table [1] [[0]])) (by decide)

theorem medial :
    ¬ ∀ (θ : Row → Bool), Partial.Medial (Partial.results (Odbas.Table.thetaJoin θ)) := fun h =>
  absurd ((Partial.medial_iff _).mp (h (fun r => r ≠ ∅)) (table [] [[]]) (table [] [[]]) (table [0] [[0]]) (table [1] [[0]])) (by decide)

theorem jordan_identity : Partial.JordanIdentity (Partial.results (Odbas.Table.thetaJoin θ)) :=
  thetaJoin_jordanIdentity θ

theorem central :
    ¬ ∀ (θ : Row → Bool), Partial.Central (Partial.results (Odbas.Table.thetaJoin θ)) := fun h =>
  absurd ((Partial.central_iff _).mp (h (fun _ => true)) (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible :
    ¬ ∀ (θ : Row → Bool), Partial.LeftDivisible (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_leftDivisible (h fun _ => true)

theorem right_divisible :
    ¬ ∀ (θ : Row → Bool), Partial.RightDivisible (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => (thetaJoin_apart _).not_rightDivisible (h fun _ => true)

theorem centerless :
    ¬ ∀ (θ : Row → Bool), Partial.Centerless (Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => by
    obtain ⟨_, h, _⟩ := h fun _ => false; exact thetaJoin_false (h unit).1

theorem left_involutory :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.LeftInvolutory (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => closed fun θ => by
    have := h θ
    exact fun a b => (this a b).imp fun _ k => k.1

theorem torsion_free :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.TorsionFree (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => unital fun θ => by
    have := h θ
    exact Classical.not_not.mp fun u => Repeats.not_unital (well_defined θ) u this

theorem diassociative :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.Diassociative (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => left_alternative fun θ => by
    have := h θ
    exact Classical.not_not.mp fun u => Repeats.not_left_alternative u this

theorem functionally_complete :
    ∀ (θ : Odbas.Row → Bool), ¬ Partial.FunctionallyComplete (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun θ => Repeats.not_complete_of (z := blank ∅) (b := blank {0}) (fun v h => by
    have h : thetaJoin θ (blank ∅) (blank ∅) = some v := h
    rw [thetaJoin_eq] at h
    rw [← h.2]; ext <;> simp [select, join, blank]) (by decide)

theorem semisymmetric :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.Semisymmetric (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => closed fun θ => by
    obtain h := h θ
    exact Classical.byContradiction fun n => Partial.not_semisymmetric_of n h

theorem inverse_property :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.InverseProperty (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => closed fun θ => by
    obtain h := h θ
    exact Classical.byContradiction fun n => Partial.not_inverseProperty_of n h

theorem nilpotent :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.Nilpotent (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => closed fun θ => by
    obtain h := h θ
    exact Classical.byContradiction fun n => Partial.not_nilpotent_of n h

theorem solvable :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.Solvable (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => closed fun θ => by
    obtain h := h θ
    exact Classical.byContradiction fun n => Partial.not_solvable_of n h

theorem simple :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.Simple (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => closed fun θ => by
    obtain h := h θ
    exact Classical.byContradiction fun n => Partial.not_simple_of n h

theorem left_regular :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.LeftRegular (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => LeftRegular.not_of (well_defined _) (a := table [0] [[0]]) (b := table [] [[]]) (v := table [0] [[0]]) (by decide) (by decide) (h fun _ => true)

theorem radicable :
    ∀ (θ : Odbas.Row → Bool), ¬ Partial.Radicable (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun θ => Radicable.Parts.not_square (a := table [0] [[0]]) fun x h => by
    simp only [Partial.results, Table.thetaJoin, Table.product] at h
    split_ifs at h with d
    · have c := congrArg Table.columns (Option.some.inj h)
      rw [show (Table.select θ (Table.join x x)).columns = x.columns ∪ x.columns from rfl, disjoint_self.mp d] at c
      exact absurd c (by decide)
    · cases h

theorem rigid :
    ¬ ∀ (θ : Odbas.Row → Bool), Partial.Rigid (Odbas.Partial.results (Odbas.Table.thetaJoin θ)) :=
  fun h => TableSymmetries.part TableSymmetries.turn_theta (h fun _ => true)

end binary.relation.theta_join
