import Mathlib.Basic.Real.Basic
import Odbas

/-! (ℝ^{i₁×…×iₙ}, id) -/

namespace unary.tensor_n.id
open Odbas
variable (n : ℕ) (i : Fin n → ℕ) [∀ k, NeZero (i k)]
set_option linter.unusedSectionVars false

private theorem two : (0 : (∀ k, Fin (i k)) → ℝ) ≠ 1 := zero_ne_one

theorem well_defined :
    Unary.WellDefined (id : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun _ => rfl

theorem constant :
    ¬ Unary.Constant (id : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun h => two _ _ (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : ((∀ k, Fin (i k)) → ℝ) → ((∀ k, Fin (i k)) → ℝ)) :=
  fun h => two _ _ (h _ _)

end unary.tensor_n.id
