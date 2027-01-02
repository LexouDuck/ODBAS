import Odbas.PartialTableFacts
import Odbas.Twice

/-! (R, γ) -/

namespace unary.relation.aggregate
open Odbas Odbas.Table
variable (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ)
set_option linter.unusedSectionVars false

private def count (rows : Finset Row) : Option ℕ := some rows.card
private def one : Table := table [0] [[1]]
private def two : Table := table [0] [[5], [6]]

theorem well_defined : PartialUnary.WellDefined (PartialUnary.results (aggregate X y g)) :=
  PartialUnary.wellDefined

theorem closed :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Closed (PartialUnary.results (aggregate X y g)) :=
  fun h => by
    obtain ⟨_, h⟩ := h {0} 0 count (blank ∅); exact absurd h (by simp [aggregate, blank])

theorem has_fixed_point :
    PartialUnary.HasFixedPoint (PartialUnary.results (aggregate X y g)) :=
  ⟨_, aggregate_blank X y g⟩

theorem identity :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Identity (PartialUnary.results (aggregate X y g)) :=
  fun h =>
    absurd (h ∅ 0 count (blank ∅)) (by decide)

theorem anti_identity :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.AntiIdentity (PartialUnary.results (aggregate X y g)) :=
  fun h =>
    h ∅ 0 count (blank {0}) (by decide)

theorem constant :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Constant (PartialUnary.results (aggregate X y g)) :=
  fun h =>
    absurd ((h ∅ 0 count unit (blank ∅) one).mp (by decide)) (by decide)

theorem involutive :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Involutive (PartialUnary.results (aggregate X y g)) :=
  fun h => by
    obtain ⟨_, _, h⟩ := h ∅ 0 count (blank ∅); exact absurd (aggregate_columns h) (by decide)

theorem idempotent :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Idempotent (PartialUnary.results (aggregate X y g)) :=
  fun h =>
    absurd (PartialUnary.idempotent_iff.mp (h ∅ 0 count) two) (by decide)

theorem unipotent :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Unipotent (PartialUnary.results (aggregate X y g)) :=
  fun h =>
    absurd (PartialUnary.unipotent_iff.mp (h ∅ 0 count) unit (blank ∅)) (by decide)

theorem potent :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Potent (PartialUnary.results (aggregate X y g)) :=
  fun h => by
    -- there are 2 rows, then always 1
    have powers : ∀ n v, PartialUnary.Power (PartialUnary.results (aggregate ∅ 0 count)) two (n + 2) v →
        v = one := fun n => by
      induction n with
      | zero =>
        rintro v ⟨w, ⟨_, rfl, h⟩, k⟩
        cases (show aggregate ∅ 0 count two = some (table [0] [[2]]) by decide).symm.trans h
        exact Option.some.inj (k.symm.trans (by decide))
      | succ n ih =>
        rintro v ⟨w, h, k⟩
        cases ih w h; exact Option.some.inj (k.symm.trans (by decide))
    obtain ⟨n, h⟩ := h ∅ 0 count two
    exact absurd (powers n (table [0] [[2]]) ((h _).mpr (by decide))) (by decide)

theorem injective :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Injective (PartialUnary.results (aggregate X y g)) :=
  fun h =>
    absurd (h ∅ 0 count unit one one (by decide) (by decide)) (by decide)

theorem surjective :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Row → Option ℕ), PartialUnary.Surjective (PartialUnary.results (aggregate X y g)) :=
  fun h => by
    obtain ⟨_, h⟩ := h ∅ 0 count (blank ∅); exact absurd (aggregate_columns h) (by decide)

theorem has_unique_fixed_point :
    ¬ ∀ (X : Finset ℕ) (y : ℕ) (g : Finset Odbas.Row → Option ℕ), PartialUnary.HasUniqueFixedPoint (Odbas.PartialUnary.results (Odbas.Table.aggregate X y g)) :=
  fun h => Twice.two (blank {0}) (table [0] [[1]]) (by decide) (by decide) (by decide) (h ∅ 0 count)

end unary.relation.aggregate
