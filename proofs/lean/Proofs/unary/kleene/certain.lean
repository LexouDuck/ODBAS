import Odbas

/-! (K₃, □) -/

namespace unary.kleene.certain
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Kleene.certain := by decide
theorem closed : Closed Odbas.Kleene.certain := by decide
theorem has_fixed_point : HasFixedPoint Odbas.Kleene.certain := by decide
theorem identity : ¬ Identity Odbas.Kleene.certain := by decide
theorem anti_identity : ¬ AntiIdentity Odbas.Kleene.certain := by decide
theorem constant : ¬ Constant Odbas.Kleene.certain := by decide
theorem involutive : ¬ Involutive Odbas.Kleene.certain := by decide
theorem idempotent : Idempotent Odbas.Kleene.certain := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.certain := by decide
theorem injective : ¬ Injective Odbas.Kleene.certain := by decide
theorem surjective : ¬ Surjective Odbas.Kleene.certain := by decide

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.Kleene.certain :=
  by decide

end unary.kleene.certain
