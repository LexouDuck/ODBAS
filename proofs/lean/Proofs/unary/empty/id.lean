import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas

/-! (∅, id) -/

namespace unary.empty.id
open Odbas

theorem well_defined : Unary.WellDefined (id : Empty → Empty) := fun _ _ h => h

theorem closed : Unary.Closed (id : Empty → Empty) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : ¬ Unary.HasFixedPoint (id : Empty → Empty) := nofun

theorem identity : Unary.Identity (id : Empty → Empty) := fun _ => rfl

theorem anti_identity : Unary.AntiIdentity (id : Empty → Empty) := nofun

theorem constant : Unary.Constant (id : Empty → Empty) := nofun

theorem unipotent : Unary.Unipotent (id : Empty → Empty) := nofun

theorem decreasing : Unary.Decreasing (id : Empty → Empty) := nofun

theorem strictly_decreasing : Unary.StrictlyDecreasing (id : Empty → Empty) := nofun

theorem bounded : ¬ Unary.Bounded (id : Empty → Empty) :=
  fun ⟨m, _⟩ => m.elim

end unary.empty.id
