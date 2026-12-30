import Odbas

/-! (M₃, id) -/

namespace unary.m3.id
open Odbas Odbas.Unary

theorem well_defined : WellDefined (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem closed : Closed (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem has_fixed_point : HasFixedPoint (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem identity : Identity (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem anti_identity : ¬ AntiIdentity (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem constant : ¬ Constant (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem involutive : Involutive (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem idempotent : Idempotent (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem unipotent : ¬ Unipotent (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem injective : Injective (id : Odbas.Diamond → Odbas.Diamond) := by decide
theorem surjective : Surjective (id : Odbas.Diamond → Odbas.Diamond) := by decide

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

end unary.m3.id
