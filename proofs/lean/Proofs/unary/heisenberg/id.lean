import Mathlib.Tactic.NormNum
import Odbas
import Odbas.Heisenberg

/-! (H₃(ℝ), id) -/

namespace unary.heisenberg.id
open Odbas

private theorem ne : (⟨1, 0, 0⟩ : Heisenberg) ≠ 1 := fun h => by
  have := congrArg Heisenberg.x h; norm_num at this

theorem well_defined : Unary.WellDefined (id : Odbas.Heisenberg → Odbas.Heisenberg) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Heisenberg → Odbas.Heisenberg) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.Heisenberg → Odbas.Heisenberg) :=
  ⟨1, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Heisenberg → Odbas.Heisenberg) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Heisenberg → Odbas.Heisenberg) :=
  fun h => ne (h (⟨1, 0, 0⟩) (1))

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.Heisenberg → Odbas.Heisenberg) :=
  fun h => ne (h (⟨1, 0, 0⟩) (1))

end unary.heisenberg.id
