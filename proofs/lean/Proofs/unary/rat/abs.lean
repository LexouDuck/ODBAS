import Odbas.Functions

/-! (ℚ, |…|) -/

namespace unary.rat.abs
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℚ => |x|) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun x : ℚ => |x|) := ⟨0, by norm_num⟩

theorem identity : ¬ Odbas.Unary.Identity (fun x : ℚ => |x|) :=
  fun h => by have := h (-1); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun x : ℚ => |x|) :=
  fun h => by have := h 0 1; norm_num at this

theorem involutive : ¬ Odbas.Unary.Involutive (fun x : ℚ => |x|) :=
  fun h => by have := h (-1); norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun x : ℚ => |x|) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun x : ℚ => |x|) :=
  fun h => by have := h 0 1; norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun x : ℚ => |x|) := fun _ _ h => by rw [h]

theorem injective : ¬ Odbas.Unary.Injective (fun x : ℚ => |x|) :=
  fun h => by have := h (-1) 1; norm_num at this

theorem surjective : ¬ Odbas.Unary.Surjective (fun x : ℚ => |x|) := fun h => by
  obtain ⟨x, hx⟩ := h (-1); exact absurd hx (by have := abs_nonneg x; intro h; simp only at h; linarith)

theorem increasing : ¬ Odbas.Unary.Increasing (fun x : ℚ => |x|) :=
  fun h => by have := h (-1) 0; norm_num at this

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun x : ℚ => |x|) :=
  fun h => by have := h 0 1; norm_num at this

theorem even : Odbas.Unary.Even (fun x : ℚ => |x|) := fun a => abs_neg a

theorem odd : ¬ Odbas.Unary.Odd (fun x : ℚ => |x|) := fun h => by have := h 1; norm_num at this

theorem periodic : ¬ Odbas.Unary.Periodic (fun x : ℚ => |x|) := Odbas.Functions.abs_not_periodic

theorem additive : ¬ Odbas.Unary.Additive (fun x : ℚ => |x|) :=
  fun h => by have := h 1 (-1); norm_num at this

theorem multiplicative : Odbas.Unary.Multiplicative (fun x : ℚ => |x|) := fun a b => abs_mul a b

theorem subadditive : Odbas.Unary.Subadditive (fun x : ℚ => |x|) := fun a b => abs_add_le a b

theorem convex : Odbas.Unary.Convex (fun x : ℚ => |x|) := Odbas.Functions.abs_convex

theorem continuous : Odbas.Unary.Continuous (fun x : ℚ => |x|) := _root_.continuous_abs

theorem differentiable : ¬ Odbas.Unary.Differentiable (fun x : ℚ => |x|) :=
  Odbas.Functions.abs_not_differentiable

end unary.rat.abs
