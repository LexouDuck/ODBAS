import Odbas

/-! (K₃, ¬…) -/

namespace unary.kleene.not
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Kleene.not := by decide
theorem closed : Closed Odbas.Kleene.not := by decide
theorem has_fixed_point : HasFixedPoint Odbas.Kleene.not := by decide
theorem identity : ¬ Identity Odbas.Kleene.not := by decide
theorem anti_identity : ¬ AntiIdentity Odbas.Kleene.not := by decide
theorem constant : ¬ Constant Odbas.Kleene.not := by decide
theorem involutive : Involutive Odbas.Kleene.not := by decide
theorem idempotent : ¬ Idempotent Odbas.Kleene.not := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.not := by decide
theorem injective : Injective Odbas.Kleene.not := by decide
theorem surjective : Surjective Odbas.Kleene.not := by decide

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.Kleene.not :=
  by decide

end unary.kleene.not
