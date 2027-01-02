import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Odbas.Analysis
import Odbas.Bounds
import Odbas.NearMisses
import Odbas.RealAsymptotes
import Odbas.Reals
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, ³√…) -/

namespace unary.real.cbrt
open Odbas Odbas.Reals

private theorem zero : cbrt 0 = 0 := cbrt_eq (by norm_num)
private theorem one : cbrt 1 = 1 := cbrt_eq (by norm_num)
private theorem eight : cbrt 8 = 2 := cbrt_eq (by norm_num)
private theorem two : cbrt 2 < 2 := (cbrt_strictMono (by norm_num)).trans_eq eight

theorem well_defined : Unary.WellDefined Odbas.Reals.cbrt := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Odbas.Reals.cbrt := fun _ => ⟨_, rfl⟩

theorem has_fixed_point : Unary.HasFixedPoint Odbas.Reals.cbrt := ⟨1, one⟩

theorem identity : ¬ Unary.Identity Odbas.Reals.cbrt := fun h => two.ne (h 2)

theorem constant : ¬ Unary.Constant Odbas.Reals.cbrt :=
  fun h => by have := h 0 1; rw [zero, one] at this; exact zero_ne_one this

theorem involutive : ¬ Unary.Involutive Odbas.Reals.cbrt := fun h => two.ne <| by
  have := h 8; rw [eight] at this; linarith [two]

theorem idempotent : ¬ Unary.Idempotent Odbas.Reals.cbrt :=
  fun h => two.ne (by have := h 8; rwa [eight] at this)

theorem unipotent : ¬ Unary.Unipotent Odbas.Reals.cbrt :=
  fun h => zero_ne_one (by have := h 0 1; rwa [zero, zero, one, one] at this)

theorem potent : ¬ Unary.Potent Odbas.Reals.cbrt := fun h => by
  -- from 8 to 2, and then below 2
  have low : ∀ n, Unary.power cbrt 8 (n + 2) < 2 := fun n => by
    induction n with
    | zero => show cbrt (cbrt 8) < 2; rw [eight]; exact two
    | succ n ih => exact (cbrt_strictMono ih).trans two
  obtain ⟨n, h⟩ := h 8
  exact (low n).ne (h.trans eight)

theorem injective : Unary.Injective Odbas.Reals.cbrt :=
  fun _ _ n h => n (cbrt_strictMono.injective h)

theorem surjective : Unary.Surjective Odbas.Reals.cbrt := fun a => ⟨a ^ 3, cbrt_eq rfl⟩

theorem increasing : Unary.Increasing Odbas.Reals.cbrt := fun _ _ h => cbrt_strictMono.monotone h

theorem strictly_increasing : Unary.StrictlyIncreasing Odbas.Reals.cbrt :=
  fun _ _ h => cbrt_strictMono h

theorem decreasing : ¬ Unary.Decreasing Odbas.Reals.cbrt :=
  fun h => by have := h 0 1 zero_le_one; rw [zero, one] at this; linarith

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Odbas.Reals.cbrt :=
  fun h => by have := h 0 1 one_pos; rw [zero, one] at this; linarith

theorem odd : Unary.Odd Odbas.Reals.cbrt := cbrt_neg

theorem even : ¬ Unary.Even Odbas.Reals.cbrt :=
  fun h => by have := h 1; rw [cbrt_neg, one] at this; linarith

theorem periodic : ¬ Unary.Periodic Odbas.Reals.cbrt :=
  fun ⟨p, n, h⟩ => n <| by have := cbrt_strictMono.injective (h 0); linarith

theorem additive : ¬ Unary.Additive Odbas.Reals.cbrt :=
  fun h => by have := h 1 1; rw [one, one_add_one_eq_two] at this; exact two.ne this

theorem subadditive : ¬ Unary.Subadditive Odbas.Reals.cbrt := fun h => by
  have := h (-1) (-1)
  rw [show (-1 + -1 : ℝ) = -2 by norm_num, cbrt_neg, cbrt_neg, one] at this; linarith [two]

theorem multiplicative : Unary.Multiplicative Odbas.Reals.cbrt :=
  fun a b => cbrt_eq (by rw [mul_pow, cube_cbrt, cube_cbrt])

theorem convex : ¬ Unary.Convex Odbas.Reals.cbrt := fun h => by
  have := h 0 8 (3 / 4) (by norm_num)
  rw [show (3 / 4 * 0 + (1 - 3 / 4) * 8 : ℝ) = 2 by norm_num, zero, eight] at this
  have l : cbrt 1 < cbrt 2 := cbrt_strictMono one_lt_two
  rw [one] at l; linarith

theorem continuous : Unary.Continuous Odbas.Reals.cbrt := cbrt_continuous

theorem differentiable : ¬ Unary.Differentiable Odbas.Reals.cbrt := fun h => by
  -- otherwise the slope of (³√x)³ = x at 0 would be 3 × 0² × …
  have d := ((h 0).hasDerivAt.pow 3).congr_of_eventuallyEq (.of_forall fun x => (cube_cbrt x).symm)
  have := d.unique (hasDerivAt_id' 0)
  rw [zero] at this; norm_num at this

theorem differentiable_except : Unary.Except.Differentiable Odbas.Reals.cbrt 0 :=
  fun a h => (cbrt_contDiffAt (n := 1) h).differentiableAt one_ne_zero

theorem continuously_differentiable_except :
    Unary.Except.ContinuouslyDifferentiable Odbas.Reals.cbrt 0 := fun a h => cbrt_contDiffAt h

theorem smooth_except : Unary.Except.Smooth Odbas.Reals.cbrt 0 := fun a h => cbrt_contDiffAt h

theorem analytic_except : Unary.Except.Analytic Odbas.Reals.cbrt 0 :=
  fun a h => (cbrt_contDiffAt h).analyticAt

theorem has_unique_fixed_point : ¬ Unary.HasUniqueFixedPoint Odbas.Reals.cbrt :=
  Twice.two 0 1 (zero) (one) (zero_ne_one)

theorem exponential : ¬ Unary.Exponential Odbas.Reals.cbrt :=
  SumsProducts.not_exponential zero 1 (one.trans_ne one_ne_zero)

theorem bounded : ¬ Unary.Bounded Odbas.Reals.cbrt :=
  Bounds.of_surjective surjective

theorem isometry : ¬ Unary.Isometry Odbas.Reals.cbrt :=
  Steepness.not_isometry 1 8 (by rw [Reals.cbrt_eq (show (1 : ℝ) ^ 3 = 1 by norm_num), Reals.cbrt_eq (show (2 : ℝ) ^ 3 = 8 by norm_num)]; norm_num [Real.dist_eq])

theorem lipschitz : ¬ Unary.Lipschitz Odbas.Reals.cbrt :=
  Slopes.cbrt

theorem uniformly_continuous : Unary.UniformlyContinuous Odbas.Reals.cbrt :=
  Slopes.cbrt_uniform

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Odbas.Reals.cbrt :=
  FarAway.continuous Reals.cbrt_continuous

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Odbas.Reals.cbrt :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => n ^ 3) (fun n => n) (fun n => by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num)) (fun n => Reals.cbrt_eq rfl) fun n => le_rfl)
    (FarAway.flees_down (fun n => -n ^ 3) (fun n => -n) (fun n => neg_le_neg (by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => Reals.cbrt_eq (by ring)) fun n => by
      rw [abs_neg, Nat.abs_cast]))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Odbas.Reals.cbrt :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.slow_up (fun n => n ^ 3) (fun n => n) (fun n => by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num)) (fun n => Reals.cbrt_eq rfl) fun n => by
      rw [Nat.abs_cast]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num))
    (FarAway.slow_down (fun n => -n ^ 3) (fun n => -n) (fun n => neg_le_neg (by exact_mod_cast FarAway.power_up n (k := 3) (by norm_num))) (fun n => Reals.cbrt_eq (by ring)) fun n => by
      rw [abs_neg, abs_neg, abs_pow, Nat.abs_cast]; exact_mod_cast FarAway.power_big n (k := 3) (by norm_num)))

end unary.real.cbrt
