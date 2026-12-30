import Odbas

/-! (𝕋, id) -/

namespace unary.trit.id
open Odbas Odbas.Unary

theorem well_defined : WellDefined (id : Odbas.Trit → Odbas.Trit) := by decide
theorem closed : Closed (id : Odbas.Trit → Odbas.Trit) := by decide
theorem has_fixed_point : HasFixedPoint (id : Odbas.Trit → Odbas.Trit) := by decide
theorem identity : Identity (id : Odbas.Trit → Odbas.Trit) := by decide
theorem anti_identity : ¬ AntiIdentity (id : Odbas.Trit → Odbas.Trit) := by decide
theorem constant : ¬ Constant (id : Odbas.Trit → Odbas.Trit) := by decide
theorem involutive : Involutive (id : Odbas.Trit → Odbas.Trit) := by decide
theorem idempotent : Idempotent (id : Odbas.Trit → Odbas.Trit) := by decide
theorem unipotent : ¬ Unipotent (id : Odbas.Trit → Odbas.Trit) := by decide
theorem injective : Injective (id : Odbas.Trit → Odbas.Trit) := by decide
theorem surjective : Surjective (id : Odbas.Trit → Odbas.Trit) := by decide

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

end unary.trit.id
