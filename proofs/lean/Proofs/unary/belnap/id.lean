import Odbas

/-! (B₄, id) -/

namespace unary.belnap.id
open Odbas Odbas.Unary

theorem well_defined : WellDefined (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem closed : Closed (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem has_fixed_point : HasFixedPoint (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem has_unique_fixed_point : ¬ HasUniqueFixedPoint (id : Odbas.Belnap → Odbas.Belnap) :=
  by decide
theorem identity : Identity (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem anti_identity : ¬ AntiIdentity (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem constant : ¬ Constant (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem involutive : Involutive (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem idempotent : Idempotent (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem unipotent : ¬ Unipotent (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem injective : Injective (id : Odbas.Belnap → Odbas.Belnap) := by decide
theorem surjective : Surjective (id : Odbas.Belnap → Odbas.Belnap) := by decide

end unary.belnap.id
