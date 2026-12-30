import Mathlib.NumberTheory.Padics.PadicIntegers
import Odbas

/-! (ℤₚ, id) -/

namespace unary.padic_int.id
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

private theorem two : (0 : PadicInt p) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : PadicInt p → PadicInt p) := fun _ _ h => h

theorem closed : Unary.Closed (id : PadicInt p → PadicInt p) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : PadicInt p → PadicInt p) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : PadicInt p → PadicInt p) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : PadicInt p → PadicInt p) :=
  fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : PadicInt p → PadicInt p) :=
  fun h => two _ (h _ _)

end unary.padic_int.id
