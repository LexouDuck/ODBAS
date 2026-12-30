import Mathlib.Tactic.Tauto
import Odbas.Subsets

/-! (𝒫(X), id) -/

namespace unary.powerset.id
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem well_defined : Unary.WellDefined (id : Set X → Set X) := by rintro a b rfl; rfl

theorem closed : Unary.Closed (id : Set X → Set X) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Set X → Set X) := ⟨∅, by simp⟩

theorem identity : Unary.Identity (id : Set X → Set X) := fun _ => rfl

theorem anti_identity : ¬ ∀ (X : Type), Unary.AntiIdentity (id : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem constant : ¬ ∀ (X : Type), Unary.Constant (id : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem involutive : Unary.Involutive (id : Set X → Set X) := fun _ => rfl

theorem idempotent : Unary.Idempotent (id : Set X → Set X) := fun _ => rfl

theorem unipotent : ¬ ∀ (X : Type), Unary.Unipotent (id : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem potent : Unary.Potent (id : Set X → Set X) := by (repeat intro); tauto

theorem injective : Unary.Injective (id : Set X → Set X) := by (repeat intro); grind

theorem surjective : Unary.Surjective (id : Set X → Set X) := fun _ => ⟨_, rfl⟩

end unary.powerset.id
