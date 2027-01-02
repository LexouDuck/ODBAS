import Odbas

/-! (K₃, known) -/

namespace unary.kleene.is_known
open Odbas Odbas.Unary

theorem well_defined : WellDefined Odbas.Kleene.isKnown := by decide
theorem closed : Closed Odbas.Kleene.isKnown := by decide
theorem has_fixed_point : HasFixedPoint Odbas.Kleene.isKnown := by decide
theorem identity : ¬ Identity Odbas.Kleene.isKnown := by decide
theorem anti_identity : ¬ AntiIdentity Odbas.Kleene.isKnown := by decide
theorem constant : ¬ Constant Odbas.Kleene.isKnown := by decide
theorem involutive : ¬ Involutive Odbas.Kleene.isKnown := by decide
theorem idempotent : ¬ Idempotent Odbas.Kleene.isKnown := by decide
theorem unipotent : Unipotent Odbas.Kleene.isKnown := by decide
theorem injective : ¬ Injective Odbas.Kleene.isKnown := by decide
theorem surjective : ¬ Surjective Odbas.Kleene.isKnown := by decide

theorem potent : ¬ Unary.Potent Odbas.Kleene.isKnown := fun h => by
  -- U gives F, and then only T
  have : ∀ n, Unary.power Odbas.Kleene.isKnown .U (n + 2) = .T := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg Odbas.Kleene.isKnown ih).trans rfl
  obtain ⟨n, h⟩ := h .U
  rw [this] at h; exact absurd h (by decide)

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Odbas.Kleene.isKnown :=
  by decide

end unary.kleene.is_known
