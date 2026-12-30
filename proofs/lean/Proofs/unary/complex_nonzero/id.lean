import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Odbas

/-! (ℂ*, id) -/

namespace unary.complex_nonzero.id
open Odbas

private theorem two : (1 : ℂˣ) ≠ -1 := fun h => by
  have := congrArg Units.val h; norm_num at this

theorem well_defined : Unary.WellDefined (id : ℂˣ → ℂˣ) := fun _ _ h => h

theorem closed : Unary.Closed (id : ℂˣ → ℂˣ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : ℂˣ → ℂˣ) := ⟨1, rfl⟩

theorem identity : Unary.Identity (id : ℂˣ → ℂˣ) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : ℂˣ → ℂˣ) := fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : ℂˣ → ℂˣ) := fun h => two (h _ _)

end unary.complex_nonzero.id
