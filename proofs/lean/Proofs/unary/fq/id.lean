import Mathlib.Algebra.Field.ZMod
import Odbas

/-! (𝔽_q, id) -/

namespace unary.fq.id
open Odbas
variable (F : Type) [Field F] [Finite F]
set_option linter.unusedSectionVars false

private theorem two : (0 : F) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : F → F) := fun _ _ h => h

theorem closed : Unary.Closed (id : F → F) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : F → F) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : F → F) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : F → F) := fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : F → F) := fun h => two _ (h _ _)

end unary.fq.id
