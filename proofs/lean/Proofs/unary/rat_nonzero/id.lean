import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NormNum
import Odbas

/-! (ℚ*, id) -/

namespace unary.rat_nonzero.id
open Odbas

private theorem two : (1 : ℚˣ) ≠ -1 := fun h => by
  have := congrArg Units.val h; norm_num at this

theorem well_defined : Unary.WellDefined (id : ℚˣ → ℚˣ) := fun _ _ h => h

theorem closed : Unary.Closed (id : ℚˣ → ℚˣ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ℚˣ → ℚˣ) := ⟨1, rfl⟩

theorem identity : Unary.Identity (id : ℚˣ → ℚˣ) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : ℚˣ → ℚˣ) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : ℚˣ → ℚˣ) := fun h => two (h _ _)

end unary.rat_nonzero.id
