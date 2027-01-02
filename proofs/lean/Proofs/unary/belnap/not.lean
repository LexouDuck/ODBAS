import Odbas

/-! (B₄, ¬…) -/

namespace unary.belnap.not
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Belnap.not := by decide
theorem closed : Closed Odbas.Belnap.not := by decide
theorem has_fixed_point : HasFixedPoint Odbas.Belnap.not := by decide
theorem has_unique_fixed_point : ¬ HasUniqueFixedPoint Odbas.Belnap.not := by decide
theorem identity : ¬ Identity Odbas.Belnap.not := by decide
theorem anti_identity : ¬ AntiIdentity Odbas.Belnap.not := by decide
theorem constant : ¬ Constant Odbas.Belnap.not := by decide
theorem involutive : Involutive Odbas.Belnap.not := by decide
theorem idempotent : ¬ Idempotent Odbas.Belnap.not := by decide
theorem unipotent : ¬ Unipotent Odbas.Belnap.not := by decide
theorem injective : Injective Odbas.Belnap.not := by decide
theorem surjective : Surjective Odbas.Belnap.not := by decide

end unary.belnap.not
