import Odbas.Functions

/-! (ℚ, round) -/

namespace unary.rat.round
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℚ => (round x : ℚ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun x : ℚ => (round x : ℚ)) :=
  ⟨0, by norm_num⟩

theorem identity : ¬ Odbas.Unary.Identity (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h (1/4); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun x : ℚ => (round x : ℚ)) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun x : ℚ => (round x : ℚ)) :=
  fun _ _ h => by rw [h]

theorem increasing : Odbas.Unary.Increasing (fun x : ℚ => (round x : ℚ)) :=
  Odbas.Functions.round_increasing

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem even : ¬ Odbas.Unary.Even (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h 1; norm_num at this

theorem odd : ¬ Odbas.Unary.Odd (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h (1/2); norm_num at this

theorem additive : ¬ Odbas.Unary.Additive (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h (1/4) (1/4); norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h (1/2) 2; norm_num at this

theorem subadditive : ¬ Odbas.Unary.Subadditive (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h (1/4) (1/4); norm_num at this

theorem convex : ¬ Odbas.Unary.Convex (fun x : ℚ => (round x : ℚ)) :=
  fun h => by have := h (1/4) (3/4) (1/2); norm_num at this

theorem continuous : ¬ Odbas.Unary.Continuous (fun x : ℚ => (round x : ℚ)) :=
  Odbas.Functions.jump_below (fun _ => 0) (a := 1/2) (b := 0) (by norm_num)
    (fun x h g => by have : round x = 0 := by rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> linarith
                     simp [this]) continuous_const (by norm_num)

end unary.rat.round
