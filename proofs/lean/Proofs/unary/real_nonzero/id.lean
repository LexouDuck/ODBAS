import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Odbas

/-! (ℝ*, id) -/

namespace unary.real_nonzero.id
open Odbas

private theorem two : (1 : ℝˣ) ≠ -1 := fun h => by
  have := congrArg Units.val h; norm_num at this

theorem well_defined : Unary.WellDefined (id : ℝˣ → ℝˣ) := fun _ _ h => h

theorem closed : Unary.Closed (id : ℝˣ → ℝˣ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ℝˣ → ℝˣ) := ⟨1, rfl⟩

theorem identity : Unary.Identity (id : ℝˣ → ℝˣ) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : ℝˣ → ℝˣ) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : ℝˣ → ℝˣ) := fun h => two (h _ _)

end unary.real_nonzero.id
