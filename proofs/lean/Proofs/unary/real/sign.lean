import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.FarAway
import Odbas.Functions
import Odbas.Pieces
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, sgn) -/

namespace unary.real.sign
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun _ => ⟨_, rfl⟩

theorem has_fixed_point :
    Odbas.Unary.HasFixedPoint (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  ⟨0, by norm_num⟩

theorem identity :
    ¬ Odbas.Unary.Identity (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h 2; norm_num at this

theorem constant :
    ¬ Odbas.Unary.Constant (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h 0 1; norm_num at this

theorem idempotent :
    Odbas.Unary.Idempotent (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  Odbas.Functions.sign_idempotent

theorem unipotent :
    ¬ Odbas.Unary.Unipotent (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h 0 1; norm_num at this

theorem well_defined :
    Odbas.Unary.WellDefined (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun _ _ h => by rw [h]

theorem increasing :
    Odbas.Unary.Increasing (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  Odbas.Functions.sign_increasing

theorem decreasing :
    ¬ Odbas.Unary.Decreasing (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h 0 1; norm_num at this

theorem even : ¬ Odbas.Unary.Even (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h 1; norm_num at this

theorem odd : Odbas.Unary.Odd (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  Odbas.Functions.sign_odd

theorem additive :
    ¬ Odbas.Unary.Additive (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h 1 1; norm_num at this

theorem multiplicative :
    Odbas.Unary.Multiplicative (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  Odbas.Functions.sign_multiplicative

theorem subadditive :
    ¬ Odbas.Unary.Subadditive (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h 2 (-1); norm_num at this

theorem convex :
    ¬ Odbas.Unary.Convex (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  fun h => by have := h (-1) 2 (1/2); norm_num at this

theorem continuous :
    ¬ Odbas.Unary.Continuous (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  Odbas.Functions.jump_above (fun _ => 1) one_pos (fun x h _ => by simp [h])
    continuous_const (by norm_num)

theorem continuous_except :
    Unary.Except.Continuous (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) 0 :=
  Odbas.Pieces.sign_continuous

theorem differentiable_except :
    Unary.Except.Differentiable (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) 0 :=
  Odbas.Pieces.sign_differentiable

theorem continuously_differentiable_except :
    Unary.Except.ContinuouslyDifferentiable (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) 0 :=
  Odbas.Pieces.sign_smooth

theorem smooth_except :
    Unary.Except.Smooth (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) 0 :=
  Odbas.Pieces.sign_smooth

theorem analytic_except :
    Unary.Except.Analytic (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) 0 :=
  Odbas.Pieces.sign_analytic

theorem has_unique_fixed_point :
    ¬ Unary.HasUniqueFixedPoint (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  Twice.two 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem exponential :
    ¬ Unary.Exponential (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem bounded : Unary.Bounded (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  ⟨-1, 1, fun a => by show -1 ≤ (if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0) ∧ (if 0 < a then (1 : ℝ) else if a < 0 then -1 else 0) ≤ 1; split_ifs <;> norm_num⟩

theorem vertically_asymptotic :
    ¬ Unary.VerticallyAsymptotic (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  FarAway.bounded 0 1 fun a => by split_ifs <;> simp

theorem horizontally_asymptotic :
    Unary.HorizontallyAsymptotic (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  FarAway.settled 1 (Set.mem_insert _ _) ((Filter.eventually_gt_atTop 0).mono fun a h => if_pos h)

theorem obliquely_asymptotic :
    ¬ Unary.ObliquelyAsymptotic (fun x : ℝ => if 0 < x then 1 else if x < 0 then -1 else 0) :=
  FarAway.total_o <|
  have h a x (e : (if 0 < a then 1 else if a < 0 then -1 else 0 : ℝ) = x) : ‖(x : ℝ)‖ ≤ 1 := by rw [← e]; split_ifs <;> simp
  FarAway.not_oblique_real (FarAway.bounded_slant FarAway.self FarAway.real_top 1 h) (FarAway.bounded_slant FarAway.self FarAway.real_bot 1 h)

end unary.real.sign
