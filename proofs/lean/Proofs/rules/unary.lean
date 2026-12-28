import Odbas.Unary

/-! The rules of `data/rules.toml` for the `unary` kind. -/

namespace rules.unary
open Odbas Odbas.Unary
variable {S : Type u} (f : S → S)

theorem identity_imp_involutive :
    Identity f → Involutive f := by
  grind

theorem identity_imp_idempotent :
    Identity f → Idempotent f := by
  grind

theorem identity_imp_increasing [LE S] :
    Identity f → Increasing f := by
  grind

theorem identity_imp_strictly_increasing [LT S] :
    Identity f → StrictlyIncreasing f := by
  grind

theorem idempotent_imp_potent :
    Idempotent f → Potent f := fun h a => ⟨0, h a⟩

theorem involutive_imp_potent :
    Involutive f → Potent f := fun h a => ⟨1, congrArg f (h a)⟩

theorem involutive_imp_bijective :
    Involutive f → Bijective f := by
  intro h
  exact ⟨fun a b n e => n (by rw [← h a, ← h b, e]), fun a => ⟨f a, h a⟩⟩

theorem constant_imp_idempotent :
    Constant f → Idempotent f := by
  grind

theorem constant_imp_unipotent :
    Constant f → Unipotent f := by
  grind

theorem injective_and_idempotent_imp_identity :
    Injective f → Idempotent f → Identity f := by
  intro h i a
  exact Classical.byContradiction fun n => h _ _ n (i a)

theorem surjective_and_idempotent_imp_identity :
    Surjective f → Idempotent f → Identity f := by
  intro s i a
  have ⟨x, h⟩ := s a
  rw [← h, i x]

theorem has_fixed_point_imp_not_anti_identity :
    HasFixedPoint f → ¬ AntiIdentity f := by
  grind

end rules.unary
