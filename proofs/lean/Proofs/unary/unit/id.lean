import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas

/-! ({∗}, id) -/

namespace unary.unit.id
open Odbas

theorem well_defined : Unary.WellDefined (id : Unit → Unit) := fun _ _ h => h

theorem closed : Unary.Closed (id : Unit → Unit) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Unit → Unit) := ⟨(), rfl⟩

theorem identity : Unary.Identity (id : Unit → Unit) := fun _ => rfl

theorem constant : Unary.Constant (id : Unit → Unit) := fun _ _ => rfl

theorem unipotent : Unary.Unipotent (id : Unit → Unit) := fun _ _ => rfl

theorem decreasing : Unary.Decreasing (id : Unit → Unit) := fun _ _ _ => le_rfl

theorem strictly_decreasing : Unary.StrictlyDecreasing (id : Unit → Unit) :=
  fun _ _ h => absurd h (lt_irrefl _)

theorem bounded : Unary.Bounded (id : Unit → Unit) :=
  by decide

end unary.unit.id
