import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.FarAway
import Odbas.Functions
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℚ, frac) -/

namespace unary.rat.frac
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℚ => Int.fract x) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun x : ℚ => Int.fract x) :=
  ⟨0, by norm_num⟩

theorem identity : ¬ Odbas.Unary.Identity (fun x : ℚ => Int.fract x) :=
  fun h => by have := h 1; norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun x : ℚ => Int.fract x) :=
  fun h => by have := h 0 (1/2); norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun x : ℚ => Int.fract x) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun x : ℚ => Int.fract x) :=
  fun h => by have := h 0 (1/2); norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun x : ℚ => Int.fract x) :=
  fun _ _ h => by rw [h]

theorem increasing : ¬ Odbas.Unary.Increasing (fun x : ℚ => Int.fract x) :=
  fun h => by have := h (1/2) 1; norm_num at this

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun x : ℚ => Int.fract x) :=
  fun h => by have := h 0 (1/2); norm_num at this

theorem even : ¬ Odbas.Unary.Even (fun x : ℚ => Int.fract x) :=
  fun h => by have := h (1/4); norm_num at this

theorem odd : ¬ Odbas.Unary.Odd (fun x : ℚ => Int.fract x) :=
  fun h => by have := h (1/2); norm_num at this

theorem periodic : Odbas.Unary.Periodic (fun x : ℚ => Int.fract x) :=
  ⟨1, one_ne_zero, fun a => Int.fract_add_one a⟩

theorem additive : ¬ Odbas.Unary.Additive (fun x : ℚ => Int.fract x) :=
  fun h => by have := h (1/2) (1/2); norm_num at this

theorem multiplicative : ¬ Odbas.Unary.Multiplicative (fun x : ℚ => Int.fract x) :=
  fun h => by have := h (1/2) 3; norm_num at this

theorem subadditive : Odbas.Unary.Subadditive (fun x : ℚ => Int.fract x) :=
  fun a b => Int.fract_add_le a b

theorem convex : ¬ Odbas.Unary.Convex (fun x : ℚ => Int.fract x) :=
  fun h => by have := h (1/2) 1 (1/2); norm_num at this

theorem continuous : ¬ Odbas.Unary.Continuous (fun x : ℚ => Int.fract x) :=
  Odbas.Functions.jump_below (fun x => x) (a := 1) one_pos
    (fun x h g => Int.fract_eq_self.mpr ⟨h.le, g⟩) continuous_id (by norm_num)

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun x : ℚ => Int.fract x) :=
  Twice.two 0 (1 / 2) (by simp) (Int.fract_eq_self.mpr (by norm_num)) (by norm_num)

theorem exponential : ¬ Unary.Exponential (fun x : ℚ => Int.fract x) :=
  SumsProducts.not_exponential (by simp) (1 / 2) (by rw [Int.fract_eq_self.mpr (by norm_num)]; norm_num)

theorem extensive : ¬ Unary.Extensive (fun x : ℚ => Int.fract x) :=
  fun h => by have := h (3 / 2); norm_num at this

theorem bounded : Unary.Bounded (fun x : ℚ => Int.fract x) :=
  ⟨0, 1, fun a => ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩⟩

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun x : ℚ => Int.fract x) :=
  FarAway.bounded 0 1 fun a => by
  rw [dist_zero_right]; rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs]; exact_mod_cast abs_le.mpr ⟨by linarith [Int.fract_nonneg a], (Int.fract_lt_one a).le⟩

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic (fun x : ℚ => Int.fract x) :=
  FarAway.total_o (FarAway.not_oblique_rat
    (FarAway.steps_on (by norm_num : (1 : ℚ) ≠ 0) (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id) (fun n => n) (fun n => 0)
      (FarAway.up fun n => by linarith) (fun n => Int.fract_natCast n) fun n => Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, n + 1, by push_cast; ring⟩)
    (FarAway.steps_on (by norm_num : (1 : ℚ) ≠ 0) (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id) (fun n => -n) (fun n => 0)
      (FarAway.down fun n => by linarith) (fun n => Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, -n, by push_cast; ring⟩) fun n => Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, -n + 1, by push_cast; ring⟩))

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun x : ℚ => Int.fract x) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.two_on (x := 0) (y := 1 / 2) (by norm_num) (FarAway.up (u := fun n => (n : ℚ)) fun n => le_rfl) (FarAway.up (u := fun n => (n + 1 / 2 : ℚ)) fun n => by linarith)
      (fun n => Int.fract_natCast n) fun n => Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, n, by push_cast; ring⟩)
    (FarAway.two_on (x := 0) (y := 1 / 2) (by norm_num) (FarAway.down (u := fun n => (-n : ℚ)) fun n => le_rfl) (FarAway.down (u := fun n => (-n - 1 / 2 : ℚ)) fun n => by linarith)
      (fun n => Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, -n, by push_cast; ring⟩) fun n => Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, -n - 1, by push_cast; ring⟩))

end unary.rat.frac
