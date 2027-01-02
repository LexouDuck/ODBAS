import Odbas.Orbits
import Odbas.PartialTableFacts
import Odbas.Twice

/-! (R, π) -/

namespace unary.relation.project
open Odbas Odbas.Table
variable (X : Finset ℕ)
set_option linter.unusedSectionVars false

theorem well_defined : PartialUnary.WellDefined (PartialUnary.results (project X)) :=
  PartialUnary.wellDefined

theorem closed :
    ¬ ∀ (X : Finset ℕ), PartialUnary.Closed (PartialUnary.results (project X)) :=
  fun h => by
    obtain ⟨_, h⟩ := h {0} (blank ∅); exact absurd h (by simp [project, blank])

theorem has_fixed_point : PartialUnary.HasFixedPoint (PartialUnary.results (project X)) :=
  ⟨blank X, project_own (blank X)⟩

theorem identity :
    ¬ ∀ (X : Finset ℕ), PartialUnary.Identity (PartialUnary.results (project X)) :=
  fun h =>
    absurd (h ∅ (blank {0})) (by decide)

theorem anti_identity :
    ¬ ∀ (X : Finset ℕ), PartialUnary.AntiIdentity (PartialUnary.results (project X)) :=
  fun h => h ∅ unit (by decide)

theorem constant :
    ¬ ∀ (X : Finset ℕ), PartialUnary.Constant (PartialUnary.results (project X)) :=
  fun h =>
    absurd ((h ∅ unit (blank ∅) unit).mp (by decide)) (by decide)

theorem involutive :
    ¬ ∀ (X : Finset ℕ), PartialUnary.Involutive (PartialUnary.results (project X)) :=
  fun h => by
    obtain ⟨_, _, h⟩ := h ∅ (blank {0}); exact absurd (project_columns h) (by decide)

theorem idempotent : PartialUnary.Idempotent (PartialUnary.results (project X)) :=
  PartialUnary.idempotent_iff.mpr (project_twice X)

theorem unipotent :
    ¬ ∀ (X : Finset ℕ), PartialUnary.Unipotent (PartialUnary.results (project X)) :=
  fun h =>
    absurd (PartialUnary.unipotent_iff.mp (h ∅) unit (blank ∅)) (by decide)

theorem potent : PartialUnary.Potent (PartialUnary.results (project X)) :=
  PartialUnary.potent_of_idempotent
    (PartialUnary.idempotent_iff.mpr (project_twice X))

theorem injective :
    ¬ ∀ (X : Finset ℕ), PartialUnary.Injective (PartialUnary.results (project X)) :=
  fun h =>
    absurd (h ∅ (blank ∅) (blank {0}) (blank ∅) (by decide) (by decide)) (by decide)

theorem surjective :
    ¬ ∀ (X : Finset ℕ), PartialUnary.Surjective (PartialUnary.results (project X)) :=
  fun h => by
    obtain ⟨_, h⟩ := h ∅ (blank {0}); exact absurd (project_columns h) (by decide)

/-- One row, with NULL everywhere. -/
private def empty_row (X : Finset ℕ) : Table := ⟨X, {nulls X}, fun r h => by
  obtain rfl := Finset.mem_singleton.mp h
  exact ⟨fun p hp q hq e => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg (·, none) e, nulls_columns X⟩⟩

theorem has_unique_fixed_point :
    ∀ (X : Finset ℕ), ¬ PartialUnary.HasUniqueFixedPoint (Odbas.PartialUnary.results (Odbas.Table.project X)) :=
  fun X => Twice.two (blank X) (empty_row X) (project_own (blank X)) (project_own (empty_row X)) fun h => by
    exact Finset.singleton_ne_empty _ (congrArg rows h).symm

theorem eventually_periodic :
    ∀ (X : Finset ℕ), PartialUnary.EventuallyPeriodic (Odbas.PartialUnary.results (Odbas.Table.project X)) :=
  fun X => Orbits.periodic fun a => Orbits.ends_from (well_defined X) fun b h =>
    -- once is enough
    Orbits.ends_same (well_defined X) (by
      have c : b.columns = X := by
        have h : project X a = some b := h
        unfold project at h; split at h; exacts [(Option.some.inj h) ▸ rfl, nomatch h]
      have := project_own b; rwa [c] at this)

end unary.relation.project
