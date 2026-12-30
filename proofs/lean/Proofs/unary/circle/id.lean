import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.Defs
import Odbas
import Odbas.Groups

/-! (𝕊¹, id) -/

namespace unary.circle.id
open Odbas

private theorem two : (0 : AddCircle (2 * Real.pi)) ≠ ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) :=
  fun h => by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h.symm
  have : (n : ℝ) * 2 = 1 := by
    rw [zsmul_eq_mul] at hn
    exact mul_right_cancel₀ Real.pi_ne_zero (by rw [one_mul, mul_assoc, hn])
  have : n * 2 = 1 := by exact_mod_cast this
  omega

theorem well_defined :
    Unary.WellDefined (id : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Unary.HasFixedPoint (id : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  ⟨0, rfl⟩

theorem identity :
    Unary.Identity (id : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) := fun _ => rfl

theorem constant :
    ¬ Unary.Constant (id : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  fun h => two (h _ _)

theorem unipotent :
    ¬ Unary.Unipotent (id : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
  fun h => two (h _ _)

end unary.circle.id
