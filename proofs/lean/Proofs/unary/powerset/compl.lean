import Odbas.Subsets

/-! (𝒫(X), …ᶜ) -/

namespace unary.powerset.compl
open Odbas Odbas.Subsets
variable (X : Type)
set_option linter.unusedSectionVars false

theorem well_defined : Unary.WellDefined ((·ᶜ) : Set X → Set X) := by rintro a b rfl; rfl

theorem closed : Unary.Closed ((·ᶜ) : Set X → Set X) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : ¬ ∀ (X : Type), Unary.HasFixedPoint ((·ᶜ) : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem identity : ¬ ∀ (X : Type), Unary.Identity ((·ᶜ) : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem anti_identity : ¬ ∀ (X : Type), Unary.AntiIdentity ((·ᶜ) : Set X → Set X) :=
  fun h =>
    h Empty ∅ (Subsingleton.elim _ _)

theorem anti_identity_except :
    ∀ (X : Type) [Nonempty X], Unary.AntiIdentity ((·ᶜ) : Set X → Set X) :=
  fun X _ a => compl_ne_self

theorem constant : ¬ ∀ (X : Type), Unary.Constant ((·ᶜ) : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem involutive : Unary.Involutive ((·ᶜ) : Set X → Set X) :=
  by (repeat intro); ext; simp

theorem idempotent : ¬ ∀ (X : Type), Unary.Idempotent ((·ᶜ) : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem unipotent : ¬ ∀ (X : Type), Unary.Unipotent ((·ᶜ) : Set X → Set X) :=
  fun h => absurd (h Bool) (by subsets)

theorem surjective : Unary.Surjective ((·ᶜ) : Set X → Set X) := fun a => ⟨aᶜ, by simp⟩

end unary.powerset.compl
