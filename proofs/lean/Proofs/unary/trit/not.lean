import Odbas

/-! (𝕋, ¬…) -/

namespace unary.trit.not
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Trit.not := by decide
theorem closed : Closed Odbas.Trit.not := by decide
theorem has_fixed_point : HasFixedPoint Odbas.Trit.not := by decide
theorem identity : ¬ Identity Odbas.Trit.not := by decide
theorem anti_identity : ¬ AntiIdentity Odbas.Trit.not := by decide
theorem constant : ¬ Constant Odbas.Trit.not := by decide
theorem involutive : Involutive Odbas.Trit.not := by decide
theorem idempotent : ¬ Idempotent Odbas.Trit.not := by decide
theorem unipotent : ¬ Unipotent Odbas.Trit.not := by decide
theorem injective : Injective Odbas.Trit.not := by decide
theorem surjective : Surjective Odbas.Trit.not := by decide

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.Trit.not :=
  by decide

end unary.trit.not
