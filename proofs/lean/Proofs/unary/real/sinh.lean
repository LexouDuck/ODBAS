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

/-! (ℝ, sinh) -/

namespace unary.real.sinh
open Odbas Odbas.Climbing Odbas.Hyperbolic

private theorem two : Real.sinh 1 + Real.sinh 1 < Real.sinh 2 := by
  rw [sinh_two]; nlinarith [one_lt_sinh, one_lt_cosh_one]

theorem well_defined : Unary.WellDefined Real.sinh := fun _ _ h => by rw [h]

theorem closed : Unary.Closed Real.sinh := fun _ => ⟨_, rfl⟩

theorem identity : ¬ Unary.Identity Real.sinh := fun h => one_lt_sinh.ne' (h 1)

theorem involutive : ¬ Unary.Involutive Real.sinh :=
  not_involutive Real.sinh_strictMono one_lt_sinh.ne'

theorem idempotent : ¬ Unary.Idempotent Real.sinh :=
  not_idempotent Real.sinh_strictMono one_lt_sinh.ne'

theorem potent : ¬ Unary.Potent Real.sinh := not_potent Real.sinh_strictMono one_lt_sinh.ne'

theorem constant : ¬ Unary.Constant Real.sinh := not_constant Real.sinh_strictMono zero_lt_one

theorem unipotent : ¬ Unary.Unipotent Real.sinh := not_unipotent Real.sinh_strictMono zero_lt_one

theorem injective : Unary.Injective Real.sinh := Climbing.injective Real.sinh_strictMono

theorem increasing : Unary.Increasing Real.sinh := Climbing.increasing Real.sinh_strictMono

theorem strictly_increasing : Unary.StrictlyIncreasing Real.sinh :=
  Climbing.strictlyIncreasing Real.sinh_strictMono

theorem decreasing : ¬ Unary.Decreasing Real.sinh :=
  not_decreasing Real.sinh_strictMono zero_lt_one

theorem strictly_decreasing : ¬ Unary.StrictlyDecreasing Real.sinh :=
  not_strictlyDecreasing Real.sinh_strictMono zero_lt_one

theorem periodic : ¬ Unary.Periodic Real.sinh := not_periodic Real.sinh_strictMono

theorem even : ¬ Unary.Even Real.sinh := not_even Real.sinh_strictMono

theorem has_fixed_point : Unary.HasFixedPoint Real.sinh := ⟨0, Real.sinh_zero⟩

theorem anti_identity : ¬ Unary.AntiIdentity Real.sinh := fun h => h 0 Real.sinh_zero

theorem surjective : Unary.Surjective Real.sinh := Real.sinh_surjective

theorem odd : Unary.Odd Real.sinh := Real.sinh_neg

theorem additive : ¬ Unary.Additive Real.sinh := fun h => by
  have := h 1 1; rw [one_add_one_eq_two] at this; exact two.ne' this

theorem subadditive : ¬ Unary.Subadditive Real.sinh := fun h => by
  have := h 1 1; rw [one_add_one_eq_two] at this; exact two.not_ge this

theorem multiplicative : ¬ Unary.Multiplicative Real.sinh := fun h => by
  have := h 1 1; rw [mul_one] at this; nlinarith [one_lt_sinh]

theorem convex : ¬ Unary.Convex Real.sinh := fun h => by
  have := h 0 (-2) (1 / 2) (by norm_num)
  rw [show 1 / 2 * (0 : ℝ) + (1 - 1 / 2) * -2 = -1 by norm_num, Real.sinh_neg, Real.sinh_neg, Real.sinh_zero] at this
  linarith [two]

theorem analytic : Unary.Analytic Real.sinh :=
  fun _ => (Real.contDiff_sinh (n := ⊤)).contDiffAt.analyticAt

theorem has_unique_fixed_point : Unary.HasUniqueFixedPoint Real.sinh :=
  ⟨0, Real.sinh_zero, fun _ h => FixedPoints.sinh_eq h⟩

theorem exponential : ¬ Unary.Exponential Real.sinh :=
  SumsProducts.not_exponential Real.sinh_zero 1 (Real.sinh_pos_iff.mpr one_pos).ne'

theorem bounded : ¬ Unary.Bounded Real.sinh :=
  Bounds.of_surjective surjective

theorem isometry : ¬ Unary.Isometry Real.sinh :=
  Steepness.not_isometry 1 0 (by
    have := Real.self_lt_sinh_iff.mpr one_pos
    rw [Real.sinh_zero, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; norm_num; exact this.ne')

theorem uniformly_continuous : ¬ Unary.UniformlyContinuous Real.sinh :=
  Slopes.sinh

theorem vertically_asymptotic : ¬ Unary.VerticallyAsymptotic Real.sinh :=
  FarAway.continuous Real.continuous_sinh

theorem horizontally_asymptotic : ¬ Unary.HorizontallyAsymptotic Real.sinh :=
  FarAway.total_h (FarAway.not_horizontal_real
    (FarAway.flees_up (fun n => 4 * n) (fun n => Real.sinh (4 * n)) FarAway.four (fun n => rfl) FarAway.sinh_up)
    (FarAway.flees_down (fun n => -(4 * n)) (fun n => -Real.sinh (4 * n)) (fun n => neg_le_neg (FarAway.four n)) (fun n => Real.sinh_neg _) fun n => by
      rw [abs_neg, abs_of_nonneg (n.cast_nonneg.trans (FarAway.sinh_up n))]; exact FarAway.sinh_up n))

theorem obliquely_asymptotic : ¬ Unary.ObliquelyAsymptotic Real.sinh :=
  FarAway.total_o (FarAway.not_oblique_real
    (FarAway.fast_up (fun n => 4 * n) (fun n => Real.sinh (4 * n)) FarAway.four (fun n => rfl) FarAway.sinh_big)
    (FarAway.fast_down (fun n => -(4 * n)) (fun n => -Real.sinh (4 * n)) (fun n => neg_le_neg (FarAway.four n)) (fun n => Real.sinh_neg _) fun n => by
      rw [abs_neg, abs_neg, abs_of_nonneg (n.cast_nonneg.trans (FarAway.sinh_up n))]; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * n)]; exact FarAway.sinh_big n))

end unary.real.sinh
