import Mathlib.Data.Fintype.EquivFin
import Odbas
import Odbas.Strings

/-! (Σ_∞*, id) -/

namespace unary.string_inf.id
open Odbas
variable (A : Type) [Infinite A]
set_option linter.unusedSectionVars false

private theorem two : ([] : List A) ≠ [Classical.arbitrary A] := nofun

theorem well_defined : Unary.WellDefined (id : List A → List A) := fun _ _ h => h

theorem closed : Unary.Closed (id : List A → List A) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : List A → List A) := ⟨[], rfl⟩

theorem identity : Unary.Identity (id : List A → List A) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : List A → List A) := fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : List A → List A) := fun h => two _ (h _ _)

end unary.string_inf.id
