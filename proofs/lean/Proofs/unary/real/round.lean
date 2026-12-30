import Mathlib.Basic.Real.Basic
import Odbas.Functions

/-! (ℝ, round) -/

namespace unary.real.round
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℝ => (round x : ℝ)) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun x : ℝ => (round x : ℝ)) :=
  ⟨0, by norm_num⟩

theorem identity : ¬ Odbas.Unary.Identity (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h (1/4); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun x : ℝ => (round x : ℝ)) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun x : ℝ => (round x : ℝ)) :=
  fun _ _ h => by rw [h]

theorem increasing : Odbas.Unary.Increasing (fun x : ℝ => (round x : ℝ)) :=
  Odbas.Functions.round_increasing

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h 0 1; norm_num at this

theorem even : ¬ Odbas.Unary.Even (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h 1; norm_num at this

theorem odd : ¬ Odbas.Unary.Odd (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h (1/2); norm_num at this

theorem additive : ¬ Odbas.Unary.Additive (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h (1/4) (1/4); norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h (1/2) 2; norm_num at this

theorem subadditive : ¬ Odbas.Unary.Subadditive (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h (1/4) (1/4); norm_num at this

theorem convex : ¬ Odbas.Unary.Convex (fun x : ℝ => (round x : ℝ)) :=
  fun h => by have := h (1/4) (3/4) (1/2); norm_num at this

theorem continuous : ¬ Odbas.Unary.Continuous (fun x : ℝ => (round x : ℝ)) :=
  Odbas.Functions.jump_below (fun _ => 0) (a := 1/2) (b := 0) (by norm_num)
    (fun x h g => by have : round x = 0 := by rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> linarith
                     simp [this]) continuous_const (by norm_num)

end unary.real.round
