import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.FarAway
import Odbas.Functions
import Odbas.Pieces
import Odbas.Slopes
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, |…|) -/

namespace unary.real.abs
open Odbas

theorem closed : Odbas.Unary.Closed (fun x : ℝ => |x|) := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Odbas.Unary.HasFixedPoint (fun x : ℝ => |x|) := ⟨0, by norm_num⟩

theorem identity : ¬ Odbas.Unary.Identity (fun x : ℝ => |x|) :=
  fun h => by have := h (-1); norm_num at this

theorem constant : ¬ Odbas.Unary.Constant (fun x : ℝ => |x|) :=
  fun h => by have := h 0 1; norm_num at this

theorem involutive : ¬ Odbas.Unary.Involutive (fun x : ℝ => |x|) :=
  fun h => by have := h (-1); norm_num at this

theorem idempotent : Odbas.Unary.Idempotent (fun x : ℝ => |x|) := fun a => by simp

theorem unipotent : ¬ Odbas.Unary.Unipotent (fun x : ℝ => |x|) :=
  fun h => by have := h 0 1; norm_num at this

theorem well_defined : Odbas.Unary.WellDefined (fun x : ℝ => |x|) := fun _ _ h => by rw [h]

theorem injective : ¬ Odbas.Unary.Injective (fun x : ℝ => |x|) :=
  fun h => by have := h (-1) 1; norm_num at this

theorem surjective : ¬ Odbas.Unary.Surjective (fun x : ℝ => |x|) := fun h => by
  obtain ⟨x, hx⟩ := h (-1); exact absurd hx (by have := abs_nonneg x; intro h; simp only at h; linarith)

theorem increasing : ¬ Odbas.Unary.Increasing (fun x : ℝ => |x|) :=
  fun h => by have := h (-1) 0; norm_num at this

theorem decreasing : ¬ Odbas.Unary.Decreasing (fun x : ℝ => |x|) :=
  fun h => by have := h 0 1; norm_num at this

theorem even : Odbas.Unary.Even (fun x : ℝ => |x|) := fun a => abs_neg a

theorem odd : ¬ Odbas.Unary.Odd (fun x : ℝ => |x|) := fun h => by have := h 1; norm_num at this

theorem periodic : ¬ Odbas.Unary.Periodic (fun x : ℝ => |x|) := Odbas.Functions.abs_not_periodic

theorem additive : ¬ Odbas.Unary.Additive (fun x : ℝ => |x|) :=
  fun h => by have := h 1 (-1); norm_num at this

theorem multiplicative : Odbas.Unary.Multiplicative (fun x : ℝ => |x|) := fun a b => abs_mul a b

theorem subadditive : Odbas.Unary.Subadditive (fun x : ℝ => |x|) := fun a b => abs_add_le a b

theorem convex : Odbas.Unary.Convex (fun x : ℝ => |x|) := Odbas.Functions.abs_convex

theorem continuous : Odbas.Unary.Continuous (fun x : ℝ => |x|) := _root_.continuous_abs

theorem differentiable : ¬ Odbas.Unary.Differentiable (fun x : ℝ => |x|) :=
  Odbas.Functions.abs_not_differentiable

theorem differentiable_except : Unary.Except.Differentiable (fun x : ℝ => |x|) 0 :=
  Odbas.Pieces.abs_differentiable

theorem continuously_differentiable_except :
    Unary.Except.ContinuouslyDifferentiable (fun x : ℝ => |x|) 0 := Odbas.Pieces.abs_smooth

theorem smooth_except : Unary.Except.Smooth (fun x : ℝ => |x|) 0 := Odbas.Pieces.abs_smooth

theorem analytic_except : Unary.Except.Analytic (fun x : ℝ => |x|) 0 := Odbas.Pieces.abs_analytic

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun x : ℝ => |x|) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun x : ℝ => |x|) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem extensive : Unary.Extensive (fun x : ℝ => |x|) :=
  le_abs_self

theorem lipschitz : Unary.Lipschitz (fun x : ℝ => |x|) :=
  Steepness.lipschitz 1 zero_le_one fun a b => by
    rw [Real.dist_eq, Real.dist_eq, one_mul]; exact abs_abs_sub_abs_le _ _

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun x : ℝ => |x|) :=
  FarAway.continuous (by fun_prop)

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (fun x : ℝ => |x|) :=
  FarAway.line 1 0 one_ne_zero (Set.mem_insert _ _) ((Filter.eventually_ge_atTop 0).mono fun a h => by simp [abs_of_nonneg h])

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun x : ℝ => |x|) :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_on FarAway.self (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => abs_of_nonneg n.cast_nonneg) fun n => by simp)
    (FarAway.flees_on FarAway.self (fun n => -n) (fun n => n) (FarAway.down fun n => le_rfl) (fun n => (abs_neg _).trans (abs_of_nonneg n.cast_nonneg)) fun n => by simp))

end unary.real.abs
