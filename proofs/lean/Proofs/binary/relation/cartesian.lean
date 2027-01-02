import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.LeftRegular
import Odbas.PartialTableFacts
import Odbas.Radicable
import Odbas.Repeats
import Odbas.Symmetries
import Odbas.TableSymmetries

/-! (R, ×) -/

namespace binary.relation.cartesian
open Odbas Odbas.Table

theorem well_defined : Partial.WellDefined (Partial.results Table.product) :=
  Partial.wellDefined _

theorem closed : ¬ Partial.Closed (Partial.results Table.product) :=
  product_apart.not_closed

theorem unital : Partial.Unital (Partial.results Table.product) :=
  ⟨unit, fun a => ⟨product_unit a, unit_product a⟩, fun e h =>
    Option.some.inj ((product_unit e).symm.trans (h unit).2)⟩

theorem left_unital : Partial.LeftUnital (Partial.results Table.product) :=
  ⟨unit, unit_product, fun e h =>
    Option.some.inj ((product_unit e).symm.trans (h unit))⟩

theorem right_unital : Partial.RightUnital (Partial.results Table.product) :=
  ⟨unit, product_unit, fun e h =>
    Option.some.inj ((unit_product e).symm.trans (h unit))⟩

theorem inversible : ¬ Partial.Inversible (Partial.results Table.product) :=
  product_apart.not_inversible

theorem left_inversible : ¬ Partial.LeftInversible (Partial.results Table.product) :=
  product_apart.not_leftInversible

theorem right_inversible : ¬ Partial.RightInversible (Partial.results Table.product) :=
  product_apart.not_rightInversible

theorem weakly_inversible : ¬ Partial.WeaklyInversible (Partial.results Table.product) :=
  product_apart.not_weaklyInversible

theorem regular : ¬ Partial.Regular (Partial.results Table.product) :=
  product_apart.not_regular

theorem uniquely_regular : ¬ Partial.UniquelyRegular (Partial.results Table.product) :=
  product_apart.not_uniquelyRegular

theorem left_cancellative : ¬ Partial.LeftCancellative (Partial.results Table.product) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (table [] []) (by decide) (by decide)) (by decide)

theorem right_cancellative : ¬ Partial.RightCancellative (Partial.results Table.product) :=
  fun h =>
    absurd (h (table [] []) (table [] []) (table [] [[]]) (table [] []) (by decide) (by decide)) (by decide)

theorem associative : Partial.Associative (Partial.results Table.product) :=
  product_associative

theorem flexible : Partial.Flexible (Partial.results Table.product) :=
  Partial.flexible_of product_associative

theorem commutative : Partial.Commutative (Partial.results Table.product) :=
  product_commutative

theorem anticommutative : ¬ Partial.Anticommutative (Partial.results Table.product) :=
  product_apart.not_anticommutative

theorem left_anticommutative :
    ¬ Partial.LeftAnticommutative (Partial.results Table.product) :=
  product_apart.not_leftAnticommutative

theorem right_anticommutative :
    ¬ Partial.RightAnticommutative (Partial.results Table.product) :=
  product_apart.not_rightAnticommutative

theorem absorbant : ¬ Partial.Absorbant (Partial.results Table.product) :=
  product_apart.not_absorbant

theorem left_absorbant : ¬ Partial.LeftAbsorbant (Partial.results Table.product) :=
  product_apart.not_leftAbsorbant

theorem right_absorbant : ¬ Partial.RightAbsorbant (Partial.results Table.product) :=
  product_apart.not_rightAbsorbant

theorem idempotent : ¬ Partial.Idempotent (Partial.results Table.product) :=
  product_apart.not_idempotent

theorem conservative : ¬ Partial.Conservative (Partial.results Table.product) := fun h =>
  absurd (h (table [] []) (table [0] [[0]])) (by decide)

theorem unipotent : ¬ Partial.Unipotent (Partial.results Table.product) := fun h =>
  absurd ((Partial.unipotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem periodic : ¬ Partial.Periodic (Partial.results Table.product) :=
  product_apart.not_periodic

theorem left_zeropotent : ¬ Partial.LeftZeropotent (Partial.results Table.product) :=
  fun h =>
    absurd ((Partial.leftZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem right_zeropotent : ¬ Partial.RightZeropotent (Partial.results Table.product) :=
  fun h =>
    absurd ((Partial.rightZeropotent_iff _).mp h (table [] []) (table [0] [])) (by decide)

theorem left_unar : ¬ Partial.LeftUnar (Partial.results Table.product) := fun h =>
  absurd ((Partial.leftUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem right_unar : ¬ Partial.RightUnar (Partial.results Table.product) := fun h =>
  absurd ((Partial.rightUnar_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_zero : ¬ Partial.LeftZero (Partial.results Table.product) := fun h =>
  absurd (h (table [] []) (table [0] [])) (by decide)

theorem right_zero : ¬ Partial.RightZero (Partial.results Table.product) := fun h =>
  absurd (h (table [] []) (table [] [[]])) (by decide)

theorem left_autodistributive :
    ¬ Partial.LeftAutodistributive (Partial.results Table.product) := fun h =>
  absurd ((Partial.leftAutodistributive_iff _).mp h (table [0] []) (table [] []) (table [] [])) (by decide)

theorem right_autodistributive :
    ¬ Partial.RightAutodistributive (Partial.results Table.product) := fun h =>
  absurd ((Partial.rightAutodistributive_iff _).mp h (table [0] []) (table [] []) (table [] [])) (by decide)

theorem power_associative : Partial.PowerAssociative (Partial.results Table.product) :=
  Partial.powerAssociative_of product_associative

theorem moufang : Partial.Moufang (Partial.results Table.product) :=
  Partial.moufang_of product_associative

theorem left_alternative : Partial.LeftAlternative (Partial.results Table.product) :=
  Partial.leftAlternative_of product_associative

theorem right_alternative : Partial.RightAlternative (Partial.results Table.product) :=
  Partial.rightAlternative_of product_associative

theorem left_semimedial : Partial.LeftSemimedial (Partial.results Table.product) :=
  Partial.leftSemimedial_of product_associative product_commutative

theorem right_semimedial : Partial.RightSemimedial (Partial.results Table.product) :=
  Partial.rightSemimedial_of product_associative product_commutative

theorem medial : Partial.Medial (Partial.results Table.product) :=
  Partial.medial_of product_associative product_commutative

theorem jordan_identity : Partial.JordanIdentity (Partial.results Table.product) :=
  Partial.jordanIdentity_of product_associative

theorem central : ¬ Partial.Central (Partial.results Table.product) := fun h =>
  absurd ((Partial.central_iff _).mp h (table [] []) (table [] []) (table [0] [])) (by decide)

theorem left_divisible : ¬ Partial.LeftDivisible (Partial.results Table.product) :=
  product_apart.not_leftDivisible

theorem right_divisible : ¬ Partial.RightDivisible (Partial.results Table.product) :=
  product_apart.not_rightDivisible

theorem centerless : ¬ Partial.Centerless (Partial.results Table.product) :=
  fun ⟨e, n, h⟩ => by
  have all (z : Table) : ∀ a v, product z a = some v ↔ product a z = some v :=
    product_commutative z
  exact absurd ((h unit (all _)).trans (h (blank ∅) (all _)).symm) (by decide)

theorem left_involutory : ¬ Partial.LeftInvolutory (Odbas.Partial.results Odbas.Table.product) :=
  Repeats.not_closed closed

theorem torsion_free : Partial.TorsionFree (Odbas.Partial.results Odbas.Table.product) :=
  Repeats.partial_conical (e := unit) (fun a => ⟨product_unit a, unit_product a⟩) fun a b h => by
    have h : product a b = some unit := h
    unfold product at h; split at h
    · have h := Option.some.inj h
      have c : a.columns ∪ b.columns = ∅ := congrArg columns h
      have bc : b.columns = ∅ := (Finset.union_eq_empty.mp c).2
      have row (r) (m : r ∈ b.rows) : r = ∅ := Finset.image_eq_empty.mp ((b.valid r m).2.trans bc)
      have one : (∅ : Row) ∈ (join a b).rows := by rw [h]; decide
      obtain ⟨p, m, _⟩ := Finset.mem_image.mp one
      have m := (Finset.mem_product.mp (Finset.mem_filter.mp m).1).2
      refine Table.ext bc (Finset.ext fun r => ⟨fun k => by rw [row r k]; decide, fun k => ?_⟩)
      obtain rfl : r = ∅ := Finset.mem_singleton.mp (Finset.mem_filter.mp k).1
      rwa [row _ m] at m
    · exact nomatch h

theorem diassociative : Partial.Diassociative (Odbas.Partial.results Odbas.Table.product) :=
  Repeats.associative associative

theorem functionally_complete :
    ¬ Partial.FunctionallyComplete (Odbas.Partial.results Odbas.Table.product) :=
  Repeats.not_complete_of (z := blank ∅) (b := blank {0}) (fun v h => Option.some.inj (Eq.trans (Eq.symm h) (by decide))) (by decide)

theorem semisymmetric : ¬ Partial.Semisymmetric (Odbas.Partial.results Odbas.Table.product) :=
  Partial.not_semisymmetric_of closed

theorem inverse_property : ¬ Partial.InverseProperty (Odbas.Partial.results Odbas.Table.product) :=
  Partial.not_inverseProperty_of closed

theorem nilpotent : ¬ Partial.Nilpotent (Odbas.Partial.results Odbas.Table.product) :=
  Partial.not_nilpotent_of closed

theorem solvable : ¬ Partial.Solvable (Odbas.Partial.results Odbas.Table.product) :=
  Partial.not_solvable_of closed

theorem simple : ¬ Partial.Simple (Odbas.Partial.results Odbas.Table.product) :=
  Partial.not_simple_of closed

theorem left_regular : ¬ Partial.LeftRegular (Odbas.Partial.results Odbas.Table.product) :=
  LeftRegular.not_of_unital well_defined right_unital idempotent

theorem radicable : ¬ Partial.Radicable (Odbas.Partial.results Odbas.Table.product) :=
  Radicable.Parts.not_square (a := table [0] [[0]]) fun x h => by
    simp only [Partial.results, Table.product] at h
    split_ifs at h with d
    have c := congrArg Table.columns (Option.some.inj h)
    rw [show (Table.join x x).columns = x.columns ∪ x.columns from rfl, disjoint_self.mp d] at c
    exact absurd c (by decide)

theorem rigid : ¬ Partial.Rigid (Odbas.Partial.results Odbas.Table.product) :=
  TableSymmetries.part TableSymmetries.turn_product

end binary.relation.cartesian
