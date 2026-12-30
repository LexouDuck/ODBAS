import Mathlib.Algebra.Field.ZMod
import Odbas

/-! (𝔽ₚ, id) -/

namespace unary.fp.id
open Odbas
variable (p : ℕ) [Fact p.Prime]
set_option linter.unusedSectionVars false

private theorem two : (0 : ZMod p) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : ZMod p → ZMod p) := fun _ _ h => h

theorem closed : Unary.Closed (id : ZMod p → ZMod p) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ZMod p → ZMod p) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : ZMod p → ZMod p) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : ZMod p → ZMod p) := fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : ZMod p → ZMod p) := fun h => two _ (h _ _)

end unary.fp.id
