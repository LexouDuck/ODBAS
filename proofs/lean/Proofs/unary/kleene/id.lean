import Odbas

/-! (K₃, id) -/

namespace unary.kleene.id
open Odbas Odbas.Unary

theorem well_defined : WellDefined (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem closed : Closed (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem has_fixed_point : HasFixedPoint (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem identity : Identity (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem anti_identity : ¬ AntiIdentity (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem constant : ¬ Constant (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem involutive : Involutive (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem idempotent : Idempotent (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem unipotent : ¬ Unipotent (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem injective : Injective (id : Odbas.Kleene → Odbas.Kleene) := by decide
theorem surjective : Surjective (id : Odbas.Kleene → Odbas.Kleene) := by decide

-- Not proved here, though the rules may settle it: potent, increasing, strictly-increasing, decreasing, strictly-decreasing, even, odd, periodic, additive, multiplicative, subadditive, convex, continuous, differentiable, continuously-differentiable, smooth, analytic

end unary.kleene.id
