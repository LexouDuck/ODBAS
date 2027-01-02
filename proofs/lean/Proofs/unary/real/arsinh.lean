import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Odbas.Analysis
import Odbas.Bounds
import Odbas.FixedPoints
import Odbas.Hyperbolic
import Odbas.RealAsymptotes
import Odbas.Slopes
import Odbas.Steepness
import Odbas.SumsProducts
import Odbas.Twice

/-! (ℝ, arsinh) -/

namespace unary.real.arsinh
open Odbas Odbas.Climbing Odbas.Hyperbolic

private theorem two : Real.sinh 1 + Real.sinh 1 < Real.sinh 2 := by
  rw [sinh_two]; nlinarith [one_lt_sinh, one_lt_cosh_one]
private theorem moved : Real.arsinh 1 ≠ 1 := fun h => by
  have := congrArg Real.sinh h; rw [Real.sinh_arsinh] at this; exact one_lt_sinh.ne this

theorem well_defined : Unary.WellDefined Real.arsinh := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Real.arsinh := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity Real.arsinh := fun h => moved (h 1)

theorem involutive : ¬ Unary.Involutive Real.arsinh := not_involutive Real.arsinh_strictMono moved

theorem idempotent : ¬ Unary.Idempotent Real.arsinh := not_idempotent Real.arsinh_strictMono moved

theorem potent : ¬ Unary.Potent Real.arsinh := not_potent Real.arsinh_strictMono moved

theorem constant : ¬ Unary.Constant Real.arsinh := not_constant Real.arsinh_strictMono zero_lt_one

theorem unipotent : ¬ Unary.Unipotent Real.arsinh :=
  not_unipotent Real.arsinh_strictMono zero_lt_one

theorem injective : Unary.Injective Real.arsinh := Climbing.injective Real.arsinh_strictMono

theorem increasing : Unary.Increasing Real.arsinh := Climbing.increasing Real.arsinh_strictMono

theorem strictly_increasing : Unary.StrictlyIncreasing Real.arsinh :=
  Climbing.strictlyIncreasing Real.arsinh_strictMono

theorem decreasing : ¬ Unary.Decreasing Real.arsinh :=
  not_decreasing Real.arsinh_strictMono zero_lt_one

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Real.arsinh :=
  not_strictlyDecreasing Real.arsinh_strictMono zero_lt_one

theorem periodic : ¬ Unary.Periodic Real.arsinh := not_periodic Real.arsinh_strictMono

theorem even : ¬ Unary.Even Real.arsinh := not_even Real.arsinh_strictMono

theorem has_fixed_point : Unary.HasFixedPoint Real.arsinh := ⟨0, Real.arsinh_zero⟩

theorem anti_identity : ¬ Unary.AntiIdentity Real.arsinh := fun h => h 0 Real.arsinh_zero

theorem surjective : Unary.Surjective Real.arsinh := Real.arsinh_surjective

theorem odd : Unary.Odd Real.arsinh := Real.arsinh_neg

theorem additive : ¬ Unary.Additive Real.arsinh := fun h => by
  have := congrArg Real.sinh (h (Real.sinh 1) (Real.sinh 1))
  rw [Real.sinh_arsinh, Real.arsinh_sinh, one_add_one_eq_two] at this; exact two.ne this

theorem subadditive : ¬ Unary.Subadditive Real.arsinh := fun h => by
  have := h (Real.sinh (-1)) (Real.sinh (-1))
  rw [Real.arsinh_sinh, ← Real.sinh_le_sinh, Real.sinh_arsinh, show (-1 : ℝ) + -1 = -2 by norm_num, Real.sinh_neg,
    Real.sinh_neg] at this
  linarith [two]

theorem multiplicative : ¬ Unary.Multiplicative Real.arsinh := fun h => by
  have := h 1 1; rw [mul_one] at this
  have p : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
  exact moved (mul_left_cancel₀ p.ne' (by rw [← this, mul_one]))

theorem convex : ¬ Unary.Convex Real.arsinh := fun h => by
  have := h 0 (Real.sinh 2) (1 / 2) (by norm_num)
  rw [Real.arsinh_zero, Real.arsinh_sinh, ← Real.sinh_le_sinh, Real.sinh_arsinh,
    show 1 / 2 * (0 : ℝ) + (1 - 1 / 2) * 2 = 1 by norm_num] at this
  linarith [two]

theorem analytic : Unary.Analytic Real.arsinh :=
  fun _ => (Real.contDiff_arsinh (n := ⊤)).contDiffAt.analyticAt

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Real.arsinh :=
  ⟨0, Real.arsinh_zero, fun y h => FixedPoints.sinh_eq (by conv_lhs => rw [← show Real.arsinh y = y from h, Real.sinh_arsinh])⟩

theorem exponential : ¬ Unary.Exponential Real.arsinh :=
  SumsProducts.not_exponential Real.arsinh_zero 1 (Real.arsinh_pos_iff.mpr one_pos).ne'

theorem bounded : ¬ Unary.Bounded Real.arsinh :=
  Bounds.of_surjective surjective

theorem isometry : ¬ Unary.Isometry Real.arsinh :=
  Steepness.not_isometry (Real.sinh 1) 0 (by
    have := Real.self_lt_sinh_iff.mpr one_pos
    rw [Real.arsinh_sinh, Real.arsinh_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (show 0 < Real.sinh 1 by linarith)]; norm_num; exact this.ne)

theorem lipschitz : Unary.Lipschitz Real.arsinh :=
  Slopes.arsinh

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.arsinh :=
  FarAway.continuous Real.continuous_arsinh

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Real.arsinh :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => Real.sinh (4 * n)) (fun n => 4 * n) FarAway.sinh_up (fun n => Real.arsinh_sinh _) FarAway.four)
    (FarAway.flees_down (fun n => -Real.sinh (4 * n)) (fun n => -(4 * n)) (fun n => neg_le_neg (FarAway.sinh_up n)) (fun n => by rw [PartialUnary.graph, Real.arsinh_neg, Real.arsinh_sinh]) fun n => by
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * n)]; exact FarAway.four n))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.arsinh :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.slow_up (fun n => Real.sinh (4 * n)) (fun n => 4 * n) FarAway.sinh_up (fun n => Real.arsinh_sinh _) fun n => by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * n)]; exact FarAway.sinh_big n)
    (FarAway.slow_down (fun n => -Real.sinh (4 * n)) (fun n => -(4 * n)) (fun n => neg_le_neg (FarAway.sinh_up n)) (fun n => by rw [PartialUnary.graph, Real.arsinh_neg, Real.arsinh_sinh]) fun n => by
      rw [abs_neg, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * n)]; exact (FarAway.sinh_big n).trans (le_abs_self _)))

end unary.real.arsinh
