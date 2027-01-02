import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.FarAway
import Odbas.Functions
import Odbas.Pieces
import Odbas.RationalSlopes
import Odbas.SumsProducts
import Odbas.Twice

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

theorem differentiable_except : Unary.Except.Differentiable (fun x : ℚ => |x|) 0 :=
  Odbas.Pieces.abs_differentiable

theorem continuously_differentiable_except :
    Unary.Except.ContinuouslyDifferentiable (fun x : ℚ => |x|) 0 := Odbas.Pieces.abs_smooth

theorem smooth_except : Unary.Except.Smooth (fun x : ℚ => |x|) 0 := Odbas.Pieces.abs_smooth

theorem analytic_except : Unary.Except.Analytic (fun x : ℚ => |x|) 0 := Odbas.Pieces.abs_analytic

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint (fun x : ℚ => |x|) :=
  Twice.two 0 1 (by simp) (by simp) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential (fun x : ℚ => |x|) :=
  SumsProducts.not_exponential (by norm_num) (1) (by norm_num)

theorem extensive : Unary.Extensive (fun x : ℚ => |x|) :=
  le_abs_self

theorem lipschitz : Unary.Lipschitz (fun x : ℚ => |x|) :=
  RationalSlopes.abs

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic (fun x : ℚ => |x|) :=
  FarAway.continuous (by fun_prop)

theorem obliquely_asymptotic : Unary.ObliquelyAsymptotic (fun x : ℚ => |x|) :=
  FarAway.line 1 0 one_ne_zero (Set.mem_insert _ _) ((Filter.eventually_ge_atTop 0).mono fun a h => by simp [abs_of_nonneg h])

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic (fun x : ℚ => |x|) :=
  FarAway.total_h (FarAway.not_horizontal_rat
    (FarAway.flees_on FarAway.rat (fun n => n) (fun n => n) (FarAway.up fun n => le_rfl) (fun n => abs_of_nonneg n.cast_nonneg) fun n => by simp)
    (FarAway.flees_on FarAway.rat (fun n => -n) (fun n => n) (FarAway.down fun n => le_rfl) (fun n => (abs_neg _).trans (abs_of_nonneg n.cast_nonneg)) fun n => by simp))

end unary.rat.abs
