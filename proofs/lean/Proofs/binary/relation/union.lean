import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.PartialTableFacts
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.TableSymmetries

/-! (R, ∪) -/

namespace binary.relation.union
open Odbas Odbas.Table

private theorem assoc : Partial.Associative (Partial.results Table.union) :=
  onRows_associative Finset.union_assoc
private theorem comm : Partial.Commutative (Partial.results Table.union) := onRows_commutative Finset.union_comm
private theorem idem : Partial.Idempotent (Partial.results Table.union) := onRows_idempotent Finset.union_self

theorem well_defined : Partial.WellDefined (Partial.results Table.union) :=
  Partial.wellDefined _

theorem closed : ¬ Partial.Closed (Partial.results Table.union) :=
  same_not_closed onRows_same

theorem unital : ¬ Partial.Unital (Partial.results Table.union) :=
  Partial.unital_of_no_neutral (same_no_neutral onRows_same)

theorem left_unital : ¬ Partial.LeftUnital (Partial.results Table.union) :=
  same_not_leftUnital onRows_same

theorem right_unital : ¬ Partial.RightUnital (Partial.results Table.union) :=
  same_not_rightUnital onRows_same

theorem inversible : ¬ Partial.Inversible (Partial.results Table.union) :=
  Partial.inversible_of_no_neutral (same_no_neutral onRows_same)

theorem left_inversible : ¬ Partial.LeftInversible (Partial.results Table.union) :=
  Partial.leftInversible_of_no_neutral (same_no_neutral onRows_same)

theorem right_inversible : ¬ Partial.RightInversible (Partial.results Table.union) :=
  Partial.rightInversible_of_no_neutral (same_no_neutral onRows_same)

theorem weakly_inversible : ¬ Partial.WeaklyInversible (Partial.results Table.union) :=
  same_not_weaklyInversible onRows_same

theorem regular : Partial.Regular (Partial.results Table.union) :=
  fun a => ⟨a, a, idem a, idem a⟩

theorem uniquely_regular : Partial.UniquelyRegular (Partial.results Table.union) :=
  onRows_uniquelyRegular
    Finset.union_comm (fun x y => by rw [← Finset.union_assoc, Finset.union_self]) Finset.union_self

theorem left_cancellative : ¬ Partial.LeftCancellative (Partial.results Table.union) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (table [] [[]]) (by decide) (by decide)) (by decide)

theorem right_cancellative : ¬ Partial.RightCancellative (Partial.results Table.union) :=
  fun h =>
    absurd (h (table [] [[]]) (table [] []) (table [] [[]]) (table [] [[]]) (by decide) (by decide)) (by decide)

theorem associative : Partial.Associative (Partial.results Table.union) := assoc

theorem flexible : Partial.Flexible (Partial.results Table.union) :=
  Partial.flexible_of assoc

theorem commutative : Partial.Commutative (Partial.results Table.union) := comm

theorem centerless : ¬ Partial.Centerless (Partial.results Table.union) :=
  Partial.centerless_of_no_neutral (same_no_neutral onRows_same)

theorem anticommutative : ¬ Partial.Anticommutative (Partial.results Table.union) :=
  Partial.anticommutative_of_no_neutral (same_no_neutral onRows_same)

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (Partial.results Table.union) :=
  Partial.leftAnticommutative_of_no_neutral (same_no_neutral onRows_same)

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (Partial.results Table.union) :=
  Partial.rightAnticommutative_of_no_neutral (same_no_neutral onRows_same)

theorem absorbant : ¬ Partial.Absorbant (Partial.results Table.union) :=
  same_not_absorbant onRows_same

theorem left_absorbant : ¬ Partial.LeftAbsorbant (Partial.results Table.union) :=
  same_not_leftAbsorbant onRows_same

theorem right_absorbant : ¬ Partial.RightAbsorbant (Partial.results Table.union) :=
  same_not_rightAbsorbant onRows_same

theorem idempotent : Partial.Idempotent (Partial.results Table.union) := idem

theorem conservative : ¬ Partial.Conservative (Partial.results Table.union) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem unipotent : ¬ Partial.Unipotent (Partial.results Table.union) := fun h =>
  absurd ((Partial.unipotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem periodic : ¬ Partial.Periodic (Partial.results Table.union) :=
  Partial.periodic_of_no_neutral (same_no_neutral onRows_same)

theorem left_zeropotent : ¬ Partial.LeftZeropotent (Partial.results Table.union) :=
  fun h =>
    absurd ((Partial.leftZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent : ¬ Partial.RightZeropotent (Partial.results Table.union) :=
  fun h =>
    absurd ((Partial.rightZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem left_unar : ¬ Partial.LeftUnar (Partial.results Table.union) := fun h =>
  absurd ((Partial.leftUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar : ¬ Partial.RightUnar (Partial.results Table.union) := fun h =>
  absurd ((Partial.rightUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero : ¬ Partial.LeftZero (Partial.results Table.union) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero : ¬ Partial.RightZero (Partial.results Table.union) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem left_autodistributive :
    Partial.LeftAutodistributive (Partial.results Table.union) :=
  Partial.leftAutodistributive_of assoc comm idem

theorem right_autodistributive :
    Partial.RightAutodistributive (Partial.results Table.union) :=
  Partial.rightAutodistributive_of assoc comm idem

theorem power_associative : Partial.PowerAssociative (Partial.results Table.union) :=
  Partial.powerAssociative_of assoc

theorem moufang : Partial.Moufang (Partial.results Table.union) := Partial.moufang_of assoc

theorem left_alternative : Partial.LeftAlternative (Partial.results Table.union) :=
  Partial.leftAlternative_of assoc

theorem right_alternative : Partial.RightAlternative (Partial.results Table.union) :=
  Partial.rightAlternative_of assoc

theorem left_semimedial : Partial.LeftSemimedial (Partial.results Table.union) :=
  Partial.leftSemimedial_of assoc comm

theorem right_semimedial : Partial.RightSemimedial (Partial.results Table.union) :=
  Partial.rightSemimedial_of assoc comm

theorem medial : Partial.Medial (Partial.results Table.union) :=
  Partial.medial_of assoc comm

theorem jordan_identity : Partial.JordanIdentity (Partial.results Table.union) :=
  Partial.jordanIdentity_of assoc

theorem central : ¬ Partial.Central (Partial.results Table.union) := fun h =>
  absurd ((Partial.central_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible : ¬ Partial.LeftDivisible (Partial.results Table.union) :=
  same_not_leftDivisible onRows_same

theorem right_divisible : ¬ Partial.RightDivisible (Partial.results Table.union) :=
  same_not_rightDivisible onRows_same

theorem left_involutory : ¬ Partial.LeftInvolutory (Odbas.Partial.results Odbas.Table.union) :=
  Repeats.not_closed closed

theorem torsion_free : ¬ Partial.TorsionFree (Odbas.Partial.results Odbas.Table.union) :=
  Repeats.not_unital well_defined unital

theorem diassociative : Partial.Diassociative (Odbas.Partial.results Odbas.Table.union) :=
  Repeats.associative associative

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (Odbas.Partial.results Odbas.Table.union) :=
  Repeats.not_complete_of (z := blank ∅) (b := blank {0}) (fun v h => Option.some.inj (Eq.trans (Eq.symm h) (by decide))) (by decide)

theorem semisymmetric : ¬ Partial.Semisymmetric (Odbas.Partial.results Odbas.Table.union) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property : ¬ Partial.InverseProperty (Odbas.Partial.results Odbas.Table.union) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (Odbas.Partial.results Odbas.Table.union) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (Odbas.Partial.results Odbas.Table.union) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (Odbas.Partial.results Odbas.Table.union) :=
  Partial.not_simple_of closed

theorem left_regular : Partial.LeftRegular (Odbas.Partial.results Odbas.Table.union) :=
  LeftRegular.of_semilattice well_defined associative commutative idempotent

theorem radicable : Partial.Radicable (Odbas.Partial.results Odbas.Table.union) :=
  Radicable.Parts.of_idempotent idempotent

theorem rigid : ¬ Partial.Rigid (Odbas.Partial.results Odbas.Table.union) :=
  TableSymmetries.part (TableSymmetries.turn_onRows (· ∨ ·) fun _ _ _ => Finset.mem_union)

end binary.relation.union
