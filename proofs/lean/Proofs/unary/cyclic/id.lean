import Mathlib.Data.ZMod.Basic
import Odbas

/-! (Cₙ, id) -/

namespace unary.cyclic.id
open Odbas
variable (n : ℕ) [NeZero n]
set_option linter.unusedSectionVars false

theorem well_defined : Unary.WellDefined (id : ZMod n → ZMod n) := fun _ _ h => h

theorem closed : Unary.Closed (id : ZMod n → ZMod n) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ZMod n → ZMod n) := ⟨0, rfl⟩

theorem identity : Unary.Identity (id : ZMod n → ZMod n) := fun _ => rfl

theorem constant : ¬ ∀ (n : ℕ) [NeZero n], Unary.Constant (id : ZMod n → ZMod n) :=
  fun h => by
    exact absurd (h 2 0 1) (by decide)

theorem unipotent : ¬ ∀ (n : ℕ) [NeZero n], Unary.Unipotent (id : ZMod n → ZMod n) :=
  fun h => by
    exact absurd (h 2 0 1) (by decide)

end unary.cyclic.id
