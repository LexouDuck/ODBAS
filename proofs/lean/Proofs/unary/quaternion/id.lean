import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Odbas

/-! (ℍ, id) -/

namespace unary.quaternion.id
open Odbas

private theorem two : (0 : Quaternion ℝ) ≠ 1 := zero_ne_one

theorem well_defined : Unary.WellDefined (id : Quaternion ℝ → Quaternion ℝ) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Quaternion ℝ → Quaternion ℝ) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Quaternion ℝ → Quaternion ℝ) :=
  ⟨0, rfl⟩

theorem identity : Unary.Identity (id : Quaternion ℝ → Quaternion ℝ) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Quaternion ℝ → Quaternion ℝ) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Quaternion ℝ → Quaternion ℝ) :=
  fun h => two (h _ _)

end unary.quaternion.id
