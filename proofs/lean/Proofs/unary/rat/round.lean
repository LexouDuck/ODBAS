import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Bounds
import Odbas.FarAway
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

theorem bounded : ¬ Unary.Bounded (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  Bounds.not_bounded fun n => ⟨((⌈n⌉₊ + 1 : ℕ) : ℚ), by
    have l : n < ((⌈n⌉₊ + 1 : ℕ) : ℚ) := (Nat.le_ceil n).trans_lt (by push_cast; linarith)
    refine l.trans_eq ?_
    have := Functions.nearest_cast (K := ℚ) (⌈n⌉₊ + 1 : ℕ)
    show _ = ((Functions.nearest _ : ℤ) : ℚ)
    push_cast at this ⊢; rw [this]; push_cast; rfl⟩

theorem horizontally_asymptotic :
    ¬ Unary.HorizontallyAsymptotic (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => FarAway.round_near n _ le_rfl (by linarith)) fun n => by simp)
    (FarAway.flees_on FarAway.rat (fun n => -n) (fun n => -n) (FarAway.down fun n => le_rfl) (fun n => FarAway.round_near_neg n _ (by linarith) (by linarith)) fun n => by simp))

theorem obliquely_asymptotic :
    ¬ Unary.ObliquelyAsymptotic (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  FarAway.total_o (FarAway.not_oblique_rat
    (FarAway.steps_on (by norm_num : (1 / 4 : ℚ) ≠ 0) (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id) (fun n => n) (fun n => n)
      (FarAway.up fun n => by linarith) (fun n => FarAway.round_near n _ (by linarith) (by linarith)) fun n => FarAway.round_near n _ (by linarith) (by linarith))
    (FarAway.steps_on (by norm_num : (1 / 4 : ℚ) ≠ 0) (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id) (fun n => -n - 1 / 4) (fun n => -n)
      (FarAway.down fun n => by linarith) (fun n => FarAway.round_near_neg n _ (by linarith) (by linarith)) fun n => FarAway.round_near_neg n _ (by linarith) (by linarith)))

theorem vertically_asymptotic :
    ¬ Unary.VerticallyAsymptotic (fun x : ℚ => (Odbas.Functions.nearest x : ℚ)) :=
  FarAway.modest_total 0 1 fun a => by
  rw [Rat.dist_eq]; exact_mod_cast abs_le.mpr (by have := Int.floor_le (a + 1 / 2); have := Int.lt_floor_add_one (a + 1 / 2); have := Int.le_ceil (a - 1 / 2); have := Int.ceil_lt_add_one (a - 1 / 2); unfold Functions.nearest; split_ifs <;> push_cast <;> constructor <;> linarith)

end unary.rat.round
