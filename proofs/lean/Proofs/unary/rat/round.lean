import Odbas.Functions
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℚ, round) -/

namespace unary.rat.round
open Odbas Odbas.Functions

theorem closed : Unary.Closed (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  ⟨0, by norm_num [nearest]⟩

theorem identity : ¬ Unary.Identity (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h (1/4); norm_num [nearest] at this

theorem constant : ¬ Unary.Constant (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h 0 1; norm_num [nearest] at this

theorem idempotent : Unary.Idempotent (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) := fun a => by
  simp only [nearest_cast]

theorem unipotent : ¬ Unary.Unipotent (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h 0 1; norm_num [nearest] at this

theorem well_defined : Unary.WellDefined (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun _ _ h => by rw [h]

theorem increasing : Unary.Increasing (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  nearest_increasing

theorem decreasing : ¬ Unary.Decreasing (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h 0 1; norm_num [nearest] at this

theorem even : ¬ Unary.Even (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h 1; norm_num [nearest] at this

theorem odd : Unary.Odd (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) := fun a => by
  simp only [nearest_neg, Int.cast_neg]

theorem additive : ¬ Unary.Additive (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h (1/4) (1/4); norm_num [nearest] at this

theorem multiplicative : ¬ Unary.Multiplicative (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h (1/2) 2; norm_num [nearest] at this

theorem subadditive : ¬ Unary.Subadditive (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h (1/4) (1/4); norm_num [nearest] at this

theorem convex : ¬ Unary.Convex (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  fun h => by have := h (1/4) (3/4) (1/2); norm_num [nearest] at this

theorem continuous : ¬ Unary.Continuous (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  jump_below (fun _ => 0) (a := 1/2) (b := 0) (by norm_num)
    (fun x h g => by
      have : nearest x = 0 := by
        rw [nearest_nonneg h.le, Int.floor_eq_zero_iff]; constructor <;> linarith
      simp [this]) continuous_const (by norm_num [nearest])

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  Twice.two 0 1 (by norm_num [nearest]) (by norm_num [nearest]) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  SumsProducts.not_exponential (by norm_num [nearest]) (1) (by norm_num [nearest])

end unary.rat.round
