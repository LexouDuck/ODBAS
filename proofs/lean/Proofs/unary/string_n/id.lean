import Odbas
import Odbas.Strings

/-! (Σₙ*, id) -/

namespace unary.string_n.id
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

private theorem two : ([] : List (Fin n)) ≠ [0] := nofun

theorem well_defined : Unary.WellDefined (id : List (Fin n) → List (Fin n)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : List (Fin n) → List (Fin n)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : List (Fin n) → List (Fin n)) :=
  ⟨[], rfl⟩

theorem identity : Unary.Identity (id : List (Fin n) → List (Fin n)) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : List (Fin n) → List (Fin n)) :=
  fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : List (Fin n) → List (Fin n)) :=
  fun h => two _ (h _ _)

end unary.string_n.id
