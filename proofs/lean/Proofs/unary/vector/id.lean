import Mathlib.Basic.Real.Basic
import Odbas

/-! (ℝⁿ, id) -/

namespace unary.vector.id
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

private theorem two : (0 : Fin n → ℝ) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : (Fin n → ℝ) → (Fin n → ℝ)) := fun _ _ h => h

theorem closed : Unary.Closed (id : (Fin n → ℝ) → (Fin n → ℝ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : (Fin n → ℝ) → (Fin n → ℝ)) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : (Fin n → ℝ) → (Fin n → ℝ)) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : (Fin n → ℝ) → (Fin n → ℝ)) :=
  fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : (Fin n → ℝ) → (Fin n → ℝ)) :=
  fun h => two _ (h _ _)

end unary.vector.id
