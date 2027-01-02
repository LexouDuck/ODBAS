import Odbas.PartialTableFacts
import Odbas.Twice

/-! (R, ρ) -/

namespace unary.relation.rename
open Odbas Odbas.Table
variable (x y : ℕ)
set_option linter.unusedSectionVars false

theorem well_defined : PartialUnary.WellDefined (PartialUnary.results (rename x y)) :=
  PartialUnary.wellDefined

theorem closed : ¬ ∀ (x y : ℕ), PartialUnary.Closed (PartialUnary.results (rename x y)) :=
  fun h => by
    obtain ⟨_, h⟩ := h 0 1 (blank ∅); exact absurd (rename_defined h).1 (by decide)

theorem has_fixed_point :
    ¬ ∀ (x y : ℕ), PartialUnary.HasFixedPoint (PartialUnary.results (rename x y)) :=
  fun h => by
    obtain ⟨a, h⟩ := h 0 1; exact rename_changes 0 1 a h

theorem identity :
    ¬ ∀ (x y : ℕ), PartialUnary.Identity (PartialUnary.results (rename x y)) :=
  fun h => rename_changes 0 1 (blank ∅) (h 0 1 _)

theorem anti_identity : PartialUnary.AntiIdentity (PartialUnary.results (rename x y)) :=
  rename_changes x y

theorem constant :
    ¬ ∀ (x y : ℕ), PartialUnary.Constant (PartialUnary.results (rename x y)) := fun h =>
  absurd ((h 0 1 (blank {0}) (blank ∅) (blank {1})).mp (by decide)) (by decide)

theorem involutive :
    ¬ ∀ (x y : ℕ), PartialUnary.Involutive (PartialUnary.results (rename x y)) :=
  fun h => by
    obtain ⟨_, h, _⟩ := h 0 1 (blank ∅); exact absurd (rename_defined h).1 (by decide)

theorem idempotent :
    ¬ ∀ (x y : ℕ), PartialUnary.Idempotent (PartialUnary.results (rename x y)) := fun h =>
  absurd (PartialUnary.idempotent_iff.mp (h 0 1) (blank {0})) (by decide)

theorem unipotent : PartialUnary.Unipotent (PartialUnary.results (rename x y)) :=
  PartialUnary.unipotent_iff.mpr fun a b =>
    (rename_twice x y a).trans (rename_twice x y b).symm

theorem potent : ¬ ∀ (x y : ℕ), PartialUnary.Potent (PartialUnary.results (rename x y)) :=
  fun h => by
    obtain ⟨n, h⟩ := h 0 1 (blank {0})
    obtain ⟨b, ⟨a, _, h1⟩, h2⟩ := (h (blank {1})).mpr (by decide)
    have := rename_twice 0 1 a
    rw [show rename 0 1 a = _ from h1] at this
    exact absurd (this.symm.trans h2) (by simp)

theorem injective : PartialUnary.Injective (PartialUnary.results (rename x y)) :=
  fun _ _ _ h k =>
    have h := rename_back h
    have k := rename_back k
    Table.ext (h.1.trans k.1.symm) (h.2.trans k.2.symm)

theorem surjective :
    ¬ ∀ (x y : ℕ), PartialUnary.Surjective (PartialUnary.results (rename x y)) :=
  fun h => by
    obtain ⟨_, h⟩ := h 0 1 (blank ∅)
    exact absurd (rename_defined h).2.1.symm (Finset.insert_nonempty _ _).ne_empty

theorem has_unique_fixed_point :
    ∀ (x y : ℕ), ¬ PartialUnary.HasUniqueFixedPoint (Odbas.PartialUnary.results (Odbas.Table.rename x y)) :=
  fun x y ⟨a, h, _⟩ => rename_changes x y a h

end unary.relation.rename
