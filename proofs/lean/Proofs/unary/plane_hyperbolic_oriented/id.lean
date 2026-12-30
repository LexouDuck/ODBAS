import Mathlib.Tactic.NormNum
import Odbas
import Odbas.LineFacts

/-! (ℒ⁺(H²), id) -/

namespace unary.plane_hyperbolic_oriented.id
open Odbas

private theorem two : (⟨1, 0, 0, by norm_num⟩ : Odbas.Line (-1)) ≠ ⟨0, 1, 0, by norm_num⟩ :=
  fun h => one_ne_zero (congrArg Line.x h)

theorem well_defined : Unary.WellDefined (id : Odbas.Line (-1) → Odbas.Line (-1)) :=
  fun _ _ h => h

theorem closed : Unary.Closed (id : Odbas.Line (-1) → Odbas.Line (-1)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (id : Odbas.Line (-1) → Odbas.Line (-1)) :=
  ⟨⟨1, 0, 0, by norm_num⟩, rfl⟩

theorem identity : Unary.Identity (id : Odbas.Line (-1) → Odbas.Line (-1)) := fun _ => rfl

theorem constant : ¬ Unary.Constant (id : Odbas.Line (-1) → Odbas.Line (-1)) :=
  fun h => two (h _ _)

theorem unipotent : ¬ Unary.Unipotent (id : Odbas.Line (-1) → Odbas.Line (-1)) :=
  fun h => two (h _ _)

end unary.plane_hyperbolic_oriented.id
