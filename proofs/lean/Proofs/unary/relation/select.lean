import Odbas.PartialTableFacts
import Odbas.TableFacts
import Odbas.Twice

/-! (R, σ_φ) -/

namespace unary.relation.select
open Odbas Odbas.Table
variable (φ : Row → Bool)
set_option linter.unusedSectionVars false

theorem well_defined : Unary.WellDefined (select φ) := fun _ _ h => h ▸ rfl

theorem closed : Unary.Closed (select φ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (select φ) :=
  ⟨blank ∅, select_blank φ ∅⟩

theorem identity : ¬ ∀ (φ : Row → Bool), Unary.Identity (select φ) := fun h =>
  absurd (h (fun _ => false) unit) (by decide)

theorem anti_identity : ¬ ∀ (φ : Row → Bool), Unary.AntiIdentity (select φ) :=
  fun h =>
    h (fun _ => true) unit (by decide)

theorem constant : ¬ ∀ (φ : Row → Bool), Unary.Constant (select φ) := fun h =>
  absurd (h (fun _ => true) unit (blank ∅)) (by decide)

theorem involutive : ¬ ∀ (φ : Row → Bool), Unary.Involutive (select φ) :=
  fun h =>
    absurd (h (fun _ => false) unit) (by decide)

theorem idempotent : Unary.Idempotent (select φ) := select_select φ

theorem unipotent : ¬ ∀ (φ : Row → Bool), Unary.Unipotent (select φ) :=
  fun h =>
    absurd (h (fun _ => true) unit (blank ∅)) (by decide)

theorem potent : Unary.Potent (select φ) := fun a => ⟨0, select_select φ a⟩

theorem injective : ¬ ∀ (φ : Row → Bool), Unary.Injective (select φ) :=
  fun h =>
    h (fun _ => false) unit (blank ∅) (by decide) (by decide)

theorem surjective : ¬ ∀ (φ : Row → Bool), Unary.Surjective (select φ) :=
  fun h => by
    obtain ⟨x, hx⟩ := h (fun _ => false) unit
    have := mem_unit.mpr rfl; rw [← hx] at this
    exact Bool.false_ne_true (Finset.mem_filter.mp this).2

/-- A table without rows has none to leave out. -/
private theorem blank (φ : Row → Bool) (n : ℕ) : Table.select φ (Table.blank {n}) = Table.blank {n} := by
  ext <;> simp [Table.select, Table.blank]
private theorem ne : Table.blank {0} ≠ Table.blank {1} := fun h => by
  have := congrArg Table.columns h; simp [Table.blank] at this

theorem has_unique_fixed_point :
    ∀ (φ : Odbas.Row → Bool), ¬ Unary.HasUniqueFixedPoint (Odbas.Table.select φ) :=
  fun φ => Twice.two (Odbas.Table.blank {0}) (Odbas.Table.blank {1}) (blank φ 0) (blank φ 1) ne

end unary.relation.select
