import Odbas

/-! (N₅, id) -/

namespace unary.n5.id
open Odbas Odbas.Unary

theorem well_defined : WellDefined (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem closed : Closed (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem has_fixed_point : HasFixedPoint (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem identity : Identity (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem anti_identity : ¬ AntiIdentity (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem constant : ¬ Constant (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem involutive : Involutive (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem idempotent : Idempotent (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem unipotent : ¬ Unipotent (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem injective : Injective (id : Odbas.Pentagon → Odbas.Pentagon) := by decide
theorem surjective : Surjective (id : Odbas.Pentagon → Odbas.Pentagon) := by decide

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

end unary.n5.id
