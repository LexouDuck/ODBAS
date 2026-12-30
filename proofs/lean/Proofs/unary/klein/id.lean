import Odbas

/-! (V₄, id) -/

namespace unary.klein.id
open Odbas Odbas.Unary

theorem well_defined : WellDefined (id : Odbas.Klein → Odbas.Klein) := by decide
theorem closed : Closed (id : Odbas.Klein → Odbas.Klein) := by decide
theorem has_fixed_point : HasFixedPoint (id : Odbas.Klein → Odbas.Klein) := by decide
theorem identity : Identity (id : Odbas.Klein → Odbas.Klein) := by decide
theorem anti_identity : ¬ AntiIdentity (id : Odbas.Klein → Odbas.Klein) := by decide
theorem constant : ¬ Constant (id : Odbas.Klein → Odbas.Klein) := by decide
theorem involutive : Involutive (id : Odbas.Klein → Odbas.Klein) := by decide
theorem idempotent : Idempotent (id : Odbas.Klein → Odbas.Klein) := by decide
theorem unipotent : ¬ Unipotent (id : Odbas.Klein → Odbas.Klein) := by decide
theorem injective : Injective (id : Odbas.Klein → Odbas.Klein) := by decide
theorem surjective : Surjective (id : Odbas.Klein → Odbas.Klein) := by decide

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

end unary.klein.id
