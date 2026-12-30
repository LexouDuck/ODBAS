import Mathlib.NumberTheory.Padics.PadicNumbers
import Odbas

/-! (ℚₚ, id) -/

namespace unary.padic_rat.id
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

private theorem two : (0 : Padic p) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : Padic p → Padic p) := fun _ _ h => h

theorem closed : Unary.Closed (id : Padic p → Padic p) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Padic p → Padic p) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : Padic p → Padic p) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Padic p → Padic p) := fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Padic p → Padic p) := fun h => two _ (h _ _)

end unary.padic_rat.id
