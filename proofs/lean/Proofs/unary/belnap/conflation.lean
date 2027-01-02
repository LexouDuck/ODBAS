import Odbas

/-! (B₄, ∼…) -/

namespace unary.belnap.conflation
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Belnap.conflation := by decide
theorem closed : Closed Odbas.Belnap.conflation := by decide
theorem has_fixed_point : HasFixedPoint Odbas.Belnap.conflation := by decide
theorem has_unique_fixed_point : ¬ HasUniqueFixedPoint Odbas.Belnap.conflation := by decide
theorem identity : ¬ Identity Odbas.Belnap.conflation := by decide
theorem anti_identity : ¬ AntiIdentity Odbas.Belnap.conflation := by decide
theorem constant : ¬ Constant Odbas.Belnap.conflation := by decide
theorem involutive : Involutive Odbas.Belnap.conflation := by decide
theorem idempotent : ¬ Idempotent Odbas.Belnap.conflation := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.conflation := by decide
theorem injective : Injective Odbas.Belnap.conflation := by decide
theorem surjective : Surjective Odbas.Belnap.conflation := by decide

end unary.belnap.conflation
