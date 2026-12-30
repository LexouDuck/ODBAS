import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Odbas

/-! (D₂ₙ, id) -/

namespace unary.dihedral.id
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

private theorem two : (.r 0 : DihedralGroup n) ≠ .sr 0 := nofun

theorem well_defined : Unary.WellDefined (id : DihedralGroup n → DihedralGroup n) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : DihedralGroup n → DihedralGroup n) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : DihedralGroup n → DihedralGroup n) :=
  ⟨.r 0, rfl⟩

theorem identity : Unary.Identity (id : DihedralGroup n → DihedralGroup n) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : DihedralGroup n → DihedralGroup n) :=
  fun h => two _ (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : DihedralGroup n → DihedralGroup n) :=
  fun h => two _ (h _ _)

end unary.dihedral.id
