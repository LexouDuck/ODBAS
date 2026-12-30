import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Odbas

/-! (Q₄ₙ, id) -/

namespace unary.dicyclic.id
open Odbas
variable (n : ℕ) [Fact (2 ≤ n)]
set_option linter.unusedSectionVars false

private theorem two : (.a 0 : QuaternionGroup n) ≠ .xa 0 := nofun

theorem well_defined : Unary.WellDefined (id : QuaternionGroup n → QuaternionGroup n) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : QuaternionGroup n → QuaternionGroup n) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : QuaternionGroup n → QuaternionGroup n) := ⟨.a 0, rfl⟩

theorem identity : Unary.Identity (id : QuaternionGroup n → QuaternionGroup n) :=
  fun _ => rfl

theorem constant : ¬ Unary.Constant (id : QuaternionGroup n → QuaternionGroup n) :=
  fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : QuaternionGroup n → QuaternionGroup n) :=
  fun h => two _ (h _ _)

end unary.dicyclic.id
