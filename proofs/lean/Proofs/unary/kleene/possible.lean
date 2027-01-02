import Odbas

/-! (K₃, ◇) -/

namespace unary.kleene.possible
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Kleene.possible := by decide
theorem closed : Closed Odbas.Kleene.possible := by decide
theorem has_fixed_point : HasFixedPoint Odbas.Kleene.possible := by decide
theorem identity : ¬ Identity Odbas.Kleene.possible := by decide
theorem anti_identity : ¬ AntiIdentity Odbas.Kleene.possible := by decide
theorem constant : ¬ Constant Odbas.Kleene.possible := by decide
theorem involutive : ¬ Involutive Odbas.Kleene.possible := by decide
theorem idempotent : Idempotent Odbas.Kleene.possible := by decide
theorem unipotent : ¬ Unipotent Odbas.Kleene.possible := by decide
theorem injective : ¬ Injective Odbas.Kleene.possible := by decide
theorem surjective : ¬ Surjective Odbas.Kleene.possible := by decide

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.Kleene.possible :=
  by decide

end unary.kleene.possible
