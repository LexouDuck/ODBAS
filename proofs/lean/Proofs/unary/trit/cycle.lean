import Odbas

/-! (𝕋, ↻) -/

namespace unary.trit.cycle
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Trit.cycle := by decide
theorem closed : Closed Odbas.Trit.cycle := by decide
theorem has_fixed_point : ¬ HasFixedPoint Odbas.Trit.cycle := by decide
theorem identity : ¬ Identity Odbas.Trit.cycle := by decide
theorem anti_identity : AntiIdentity Odbas.Trit.cycle := by decide
theorem constant : ¬ Constant Odbas.Trit.cycle := by decide
theorem involutive : ¬ Involutive Odbas.Trit.cycle := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.cycle := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.cycle := by decide
theorem injective : Injective Odbas.Trit.cycle := by decide
theorem surjective : Surjective Odbas.Trit.cycle := by decide

theorem potent : Unary.Potent Odbas.Trit.cycle := fun a => ⟨2, by cases a <;> rfl⟩

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

end unary.trit.cycle
