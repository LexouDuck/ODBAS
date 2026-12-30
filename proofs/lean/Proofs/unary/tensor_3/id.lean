import Mathlib.Basic.Real.Basic
import Odbas

/-! (ℝ^{m×n×o}, id) -/

namespace unary.tensor_3.id
open Odbas
variable (m n o : ℕ) [NeZero m] [NeZero n] [NeZero o]
set_option linter.unusedSectionVars false

private theorem two : (0 : Fin m → Fin n → Fin o → ℝ) ≠ 1 := zero_ne_one

theorem well_defined :
    Unary.WellDefined (id : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun _ _ h => h

theorem closed :
    Unary.Closed (id : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  ⟨0, rfl⟩

theorem identity :
    Unary.Identity (id : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun _ => rfl

theorem constant :
    ¬ Unary.Constant (id : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun h => two _ _ _ (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : (Fin m → Fin n → Fin o → ℝ) → (Fin m → Fin n → Fin o → ℝ)) :=
  fun h => two _ _ _ (h _ _)

end unary.tensor_3.id
